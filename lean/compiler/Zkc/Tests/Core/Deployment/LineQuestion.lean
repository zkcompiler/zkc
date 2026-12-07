import Zkc.Tests.Core.Deployment.LineEveryPath
import Zkc.Core.Scheme.LinesApart
import Zkc.Core.Scheme.Theorems

/-!
What the question of a draw names, at two records of the fixtures.

`Lines.Derived.transcriptOf_injective` asks the law of the suite's unit layout at the scheme
(`Lines.UnitsLawful`). At the Schnorr record it is met (`schnorr_units_lawful`): the record's
three labels (of the statement's one input, of the commitment's site and of the challenge's)
are each read back by the format of bytes, by an evaluation in the kernel before any units;
and the point's leaf reads back every valid point (`toy_reads`). The transcript is defined at
a statement and a view of it (`schnorr_transcript_made`); two statements have two transcripts
(`schnorr_statements_differ`), and so have a commitment and another
(`schnorr_commitments_differ`).

`Lines.Derived.verifier_asks` has no hypothesis beyond that the scheme is derived
(`schnorr_verifier_asks`, `blocks_verifier_asks`). The instances below it are read off a run,
not off the theorem, by `Process.walk` on one path of the verifier in the asked world:

- At the Schnorr record (the commitment `9`, the service's unit `3`, the response `4`): what
  the verifier has got at the end is the commitment, the challenge's coin with its reach and
  the response (`schnorr_verifier_view`), and it asks once, the fixtures' service, at the
  occurrence of the challenge's first draw, with the session's bytes and the transcript of
  the statement and of the commitment and the coin (`schnorr_verifier_question`): the
  response, which comes after, is not in it.
- At the record of two blocks under an application: the verifier asks twice, and the second
  question is the transcript of the statement, the first commitment, the first coin, **the
  first response** and the second commitment (`blocks_verifier_questions`). One site occurs
  twice in it, told apart by the order. The first response is the last message of a block
  that a draw follows in the next block.

`Lines.Derived.asksOf_injective` at the Schnorr record: the automaton allows that path's
request after the commitment `9` at the statement `13` (`schnorr_request_asked`), and a
statement and a view from which it allows the same request are that statement and that view
(`schnorr_request_names`). `Lines.Derived.verifier_question_names` there: the path that is
given the commitment `9` arrives at that request (`schnorr_path_arrives`, by an evaluation of
`Process.pathBy`), and a run of the verifier at any inputs, on any path that arrives at a
draw's request with the same operands, has the statement `13` and has seen the commitment `9`
(`schnorr_runs_with_one_question`).

The session: the Schnorr record's session names its declaration (`schnorr_session_names`,
`Declaration.resolve_session_names` at the record), the two records' sessions differ, and so
the automaton of the record of two blocks allows the Schnorr path's request from no statement
and no view (`schnorr_request_is_not_of_the_blocks`); and no run of the verifier of two
blocks, at any inputs and on any path, arrives at a draw's request with the operands of the
Schnorr path's question (`blocks_never_ask_the_schnorr_question`,
`Declaration.question_names_scheme` at the two records).

One declaration under two application contexts has two sessions, by an evaluation of the
two records' bytes (`schnorr_and_application_sessions_differ`).

`Lines.Derived.verifier_questions_nodup` at the record of two blocks: on the path of
`blocks_verifier_questions`, which has two requests at a draw's occurrence
(`blocks_path_draws`, by an evaluation), the operands of those requests have no two the same
(`blocks_questions_apart`); the two transcripts have two entries after the statement's and five
(`blocks_transcripts_lengths`). The two questions of that path differ by their messages too: two
coins with nothing between, whose questions the second coin's label and the first's reach
tell apart, are in two native rows (`ideal_two_coins_questions_differ`,
`ideal_replay_questions_differ`), not in an instance here.

A coin whose reach is more than one unit and a coin whose plan reads no unit have no instance
here. The
unit layout's law is proved at the Schnorr record only. The last message of a loop's body
before the next iteration's draw, and the last message inside an application before the draw
of the next, are native rows over the fixtures of the native suite
(`Zkc/Tests/CoreExec/LineIdeal.lean`), not instances here: these fixtures have neither shape.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

set_option maxRecDepth 100000

/-! ## The record's derived part and its labels -/

theorem schnorr_derived : schnorrLines.derived.isSome = true := by kernel_rfl

/-- What the Schnorr record holds of its transcript. -/
noncomputable def schnorrDerived : schnorrLines.DerivedPart :=
  schnorrLines.derived.get schnorr_derived

theorem schnorr_some : schnorrLines.derived = some schnorrDerived :=
  (Option.some_get schnorr_derived).symm

/-- **The record's coins have one type, one law and one reach a site**
(`Lines.Derived.Covered.oneCoin`): what the cover decides of the table of the derived
coins. -/
theorem schnorr_one_coin : schnorrDerived.OneCoinASite :=
  (schnorrLines.derivedCover schnorr_some).oneCoin

/-- The site of the commitment and the site of the challenge. -/
def commitmentSite : Site := ⟨[], ⟨12⟩⟩
def challengeSite : Site := ⟨[], ⟨13⟩⟩

/-- The labels that the record's line computes. -/
theorem schnorr_labels :
    schnorrDerived.labels schnorrLines =
      [stmtLabel 0, msgLabel commitmentSite, drawLabel challengeSite] := by
  kernel_rfl

/-- A format reads back a value where its reader, on what its writer gives for the value
followed by any units, gives the value and the units: the form that an evaluation checks. -/
theorem readsBack_of_read {E U A : Type} (f : Format E U A) (a : A)
    (read : ∀ rest, (match f.write a with
      | .ok units => f.read (units ++ rest)
      | .error why => .error why) = .ok (a, rest)) :
    ∃ units, f.write a = .ok units ∧ ∀ rest, f.read (units ++ rest) = .ok (a, rest) := by
  cases wrote : f.write a with
  | error why =>
      have none_ := read []
      rw [wrote] at none_
      cases none_
  | ok units =>
      refine ⟨units, rfl, fun rest => ?_⟩
      have one := read rest
      rw [wrote] at one
      exact one

/-- **The format of bytes reads back each label of the record**, before any units. -/
theorem schnorr_labels_read :
    (schnorrDerived.format deployModel schnorrLines bytesTy).ReadsBack fun v =>
      ∃ label, label ∈ schnorrDerived.labels schnorrLines ∧
        ∃ bytes, v = labelValue deployModel label bytes := by
  intro v ⟨label, inside, bytes, same⟩
  subst same
  rw [schnorr_labels] at inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl
  · exact readsBack_of_read _ _ fun rest => by kernel_rfl
  · exact readsBack_of_read _ _ fun rest => by kernel_rfl
  · exact readsBack_of_read _ _ fun rest => by kernel_rfl

/-- The types of the statement and of what is absorbed are the point's. -/
theorem schnorr_types :
    statementOf schnorrLines.entry schnorrLines.prover schnorrLines.verifier ++
        schnorrDerived.absorbed.map (·.2.1) = [dPoint, dPoint] := by
  kernel_rfl

/-- The record's leaf of a point is the fixtures' writer and reader of a point. -/
theorem schnorr_point_leaf :
    (schnorrDerived.units.find dPoint).map (fun leaf => (leaf.write.hdr.key, leaf.read.hdr.key)) =
      some (⟨103⟩, ⟨106⟩) := by
  kernel_rfl

/-- **The suite's unit layout is lawful at the Schnorr record.** -/
theorem schnorr_units_lawful : schnorrLines.UnitsLawful deployModel schnorrDerived where
  labels := schnorr_labels_read
  values := by
    intro τ inside
    have leaves := (schnorrLines.derivedCover schnorr_some).units
    have covered := leaves τ (List.mem_cons_of_mem _ inside)
    rw [schnorr_types] at inside
    have isPoint : τ = dPoint := by
      rcases List.mem_cons.mp inside with here | later
      · exact here
      · exact List.mem_singleton.mp later
    subst isPoint
    refine Lines.Derived.format_readsBack (fun leaf at_ ref found => ?_) covered
    have isLeaf : leaf = dPoint := List.mem_singleton.mp at_
    subst isLeaf
    have keys := schnorr_point_leaf
    rw [found] at keys
    obtain ⟨wkey, rkey⟩ := Prod.mk.inj (Option.some.inj keys)
    exact toy_reads schnorrLines.admitted schnorr_over_the_fixtures.1 _ _ ref (.inr wkey)
      (.inr rkey)

/-! ## The transcript names the statement and the view -/

/-- A view of a run of the scheme: the commitment at its site, and the challenge's coin with
its reach of one unit. -/
def schnorrView (commitment : Nat) : List (Lines.Seen deployModel) :=
  [.message commitmentSite dPoint commitment, .coin challengeSite 1]

/-- A statement of the scheme: one point. -/
def schnorrStatementOf (x : Nat) : List ((τ : deployVocab.Ty) × deployModel.Val τ) :=
  [⟨dPoint, x⟩]

theorem schnorr_statement_types (x : Nat) :
    (schnorrStatementOf x).map (·.1) =
      statementOf schnorrLines.entry schnorrLines.prover schnorrLines.verifier := by
  kernel_rfl

theorem schnorr_statement_crosses (x : Nat) (valid : x < 23) :
    ∀ input, input ∈ schnorrStatementOf x →
      Ty.Crosses deployModel.toCarriers input.1 input.2 := by
  intro input inside
  cases List.mem_singleton.mp inside
  exact valid

/-- Each element of the view is at a place of the record: the commitment at a site and of a
type that the table of what is absorbed has, the challenge's coin at a site and with the reach
of a plan. -/
theorem schnorr_view_placed (commitment : Nat) :
    ∀ seen, seen ∈ schnorrView commitment →
      schnorrDerived.Placed deployModel schnorrLines seen := by
  intro seen inside
  rcases List.mem_cons.mp inside with rfl | later
  · show (schnorrDerived.absorbed.find (Slot.ofSite commitmentSite) dPoint).isSome = true
    kernel_rfl
  · cases List.mem_singleton.mp later
    have planned : (schnorrDerived.derived.any fun entry =>
        decide (entry.1.site = challengeSite) && decide (Draw.reach entry.2.2.2 = 1)) = true := by
      kernel_rfl
    obtain ⟨entry, at_, decided⟩ := List.any_eq_true.mp planned
    obtain ⟨site, reach⟩ := (Bool.and_eq_true _ _).mp decided
    exact ⟨entry, at_, of_decide_eq_true site, of_decide_eq_true reach⟩

/-- **A coin of a view at the challenge's site, at a place of the record, has the reach `1`**:
the reach in a question is the record's. `Lines.Derived.placed_reach` at the record. -/
theorem schnorr_challenge_reach {reach : Nat}
    (placed : schnorrDerived.Placed deployModel schnorrLines (.coin challengeSite reach)) :
    reach = 1 :=
  Lines.Derived.placed_reach schnorr_some placed
    (schnorr_view_placed 0 _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))

theorem schnorr_view_crosses (commitment : Nat) (valid : commitment < 23) :
    ∀ seen, seen ∈ schnorrView commitment → seen.Crosses deployModel := by
  intro seen inside
  rcases List.mem_cons.mp inside with rfl | later
  · exact valid
  · cases List.mem_singleton.mp later
    trivial

theorem schnorr_view_typed (commitment : Nat) (valid : commitment < 23) :
    ∀ seen, seen ∈ schnorrView commitment → schnorrDerived.Typed deployModel schnorrLines seen :=
  fun seen inside =>
    Lines.Derived.Typed.of (schnorr_view_placed commitment seen inside)
      (schnorr_view_crosses commitment valid seen inside)

/-- **The transcript is defined at the statement `13` and the view of the commitment `9`.** -/
theorem schnorr_transcript_made :
    (schnorrDerived.transcriptOf deployModel schnorrLines (schnorrStatementOf 13)
      (schnorrView 9)).isSome = true := by
  kernel_rfl

/-- **Two statements have two transcripts**: with the statement `8` in place of `13`, at one
view. -/
theorem schnorr_statements_differ :
    schnorrDerived.transcriptOf deployModel schnorrLines (schnorrStatementOf 13) (schnorrView 9) ≠
      schnorrDerived.transcriptOf deployModel schnorrLines (schnorrStatementOf 8)
        (schnorrView 9) := by
  intro same
  cases made : schnorrDerived.transcriptOf deployModel schnorrLines (schnorrStatementOf 13)
      (schnorrView 9) with
  | none =>
      have defined := schnorr_transcript_made
      rw [made] at defined
      cases defined
  | some transcript =>
      have named := Lines.Derived.transcriptOf_injective schnorr_some schnorr_units_lawful
        (schnorr_statement_types 13) (schnorr_statement_types 8)
        (schnorr_statement_crosses 13 (by decide)) (schnorr_statement_crosses 8 (by decide))
        (schnorr_view_typed 9 (by decide)) (schnorr_view_typed 9 (by decide)) made
        (same ▸ made)
      have values : (13 : Nat) = 8 := eq_of_heq (Sigma.mk.inj (List.cons.inj named.1).1).2
      cases values

/-- **And two commitments**: with the commitment `4` in place of `9`, at one statement. -/
theorem schnorr_commitments_differ :
    schnorrDerived.transcriptOf deployModel schnorrLines (schnorrStatementOf 13) (schnorrView 9) ≠
      schnorrDerived.transcriptOf deployModel schnorrLines (schnorrStatementOf 13)
        (schnorrView 4) := by
  intro same
  cases made : schnorrDerived.transcriptOf deployModel schnorrLines (schnorrStatementOf 13)
      (schnorrView 9) with
  | none =>
      have defined := schnorr_transcript_made
      rw [made] at defined
      cases defined
  | some transcript =>
      have named := Lines.Derived.transcriptOf_injective schnorr_some schnorr_units_lawful
        (schnorr_statement_types 13) (schnorr_statement_types 13)
        (schnorr_statement_crosses 13 (by decide)) (schnorr_statement_crosses 13 (by decide))
        (schnorr_view_typed 9 (by decide)) (schnorr_view_typed 4 (by decide)) made
        (same ▸ made)
      have first := (List.cons.inj named.2).1
      injection first with _ _ value
      cases value

/-! ## The verifier asks with the transcript of its view -/

/-- The statement that the verifier of the record has at the fixture's inputs. -/
noncomputable def schnorrStatement : List ((τ : deployVocab.Ty) × deployModel.Val τ) :=
  statementValues deployModel schnorrLines.verifier schnorrLines.prover schnorrLines.verifier
    (hideAll deployModel schnorrLines.verifier schnorrValues)

/-- It is the point `13`. -/
theorem schnorr_verifier_statement : schnorrStatement = schnorrStatementOf 13 := by kernel_rfl

/-- **The verifier of the record under its own lines, in the asked world**: what
`Lines.verifies` runs under the transport's reader. -/
noncomputable def schnorrVerifier :=
  schnorrLines.constructedVerifier deployModel (.asked idealServiceKey)
    (hideAll deployModel schnorrLines.verifier schnorrValues)

/-- **The verifier of the Schnorr record asks each draw with the transcript of the statement
and of everything that it has got from the prover**, on every path of replies. -/
theorem schnorr_verifier_asks :
    Process.Follows (fun _ _ => True)
      (schnorrDerived.asksOf deployModel schnorrLines schnorrStatement idealServiceKey
        Lines.tells)
      (Lines.seenAfter deployModel schnorrLines.prover Lines.tells)
      (fun _ _ => True) (fun _ _ => True) [] schnorrVerifier :=
  Lines.Derived.verifier_asks schnorr_some idealServiceKey _

/-- The replies along one path of the verifier in the asked world: the commitment `9`, the
service's one unit `3` at a draw, the response `4`. -/
def verifierReplies : (op : ROp deployModel) → Option ((RSig deployModel).Reply op)
  | .get _ _ _ τ =>
      match τ with
      | .nominal .point => some (9 : Nat)
      | .nominal .scalar => some (4 : Nat)
      | _ => none
  | .own (.request _) _ _ _ _ τ =>
      match τ with
      | .seq (.fin 256) (some 1) => some [3]
      | _ => none
  | .own (.coin _) _ _ _ _ _ => none
  | .give .. => some ()
  | .hear .. => none
  | .begin _ => some 0
  | .settle _ => some ()

/-- The site of the response. -/
def responseSite : Site := ⟨[], ⟨16⟩⟩

/-- **On that path the verifier returns, and what it has got is the commitment, the
challenge's coin with its reach, and the response**: the unit `3` is the challenge `3`, and
`2^4 = 9 · 13^3`. The response comes after the draw and is in the view at the end only. -/
theorem schnorr_verifier_view :
    (Process.walk verifierReplies
      (Lines.seenAfter deployModel schnorrLines.prover Lines.tells)
      schnorrVerifier 64 []).map (fun out => (out.1, out.2.toBool)) =
        some (schnorrView 9 ++ [.message responseSite dScalar (4 : Nat)], true) := by
  kernel_rfl

/-- What a role asks on a path: its requests in order, each with its service, its occurrence
and its operands. -/
def askedAfter
    (q : List (Key × Occurrence × ((ins : List deployVocab.Ty) × HList deployModel.Val ins))) :
    (op : ROp deployModel) → (RSig deployModel).Reply op →
      List (Key × Occurrence × ((ins : List deployVocab.Ty) × HList deployModel.Val ins))
  | .own (.request service) _ at' ins payload _, _ => q ++ [(service, at', ⟨ins, payload⟩)]
  | .own (.coin _) _ _ _ _ _, _ => q
  | .get .., _ => q
  | .give .., _ => q
  | .hear .., _ => q
  | .begin _, _ => q
  | .settle _, _ => q

/-- **The question on that path**, read off the run and not off the theorem: the verifier
asks once, the fixtures' service, at the occurrence of the first draw of the challenge's coin,
with the session's bytes and the transcript of the statement `13` and of the view of the
commitment `9` at that draw. The response is not in it. -/
theorem schnorr_verifier_question :
    (Process.walk verifierReplies askedAfter schnorrVerifier 64 []).map (·.1) =
      (schnorrDerived.transcriptOf deployModel schnorrLines (schnorrStatementOf 13)
        (schnorrView 9)).map fun transcript =>
        [(idealServiceKey, Telling.askedAt Lines.tells ⟨[], ⟨13⟩⟩,
          ⟨[bytesTy, transcriptTy schnorrDerived.unitTy],
            .cons (labelValue deployModel schnorrDerived.session schnorrDerived.sessionBytes)
              (.cons transcript .nil)⟩)] := by
  kernel_rfl

/-! ## The request names the statement and the view -/

/-- The transcript of the statement `13` and the view of the commitment `9`. -/
noncomputable def schnorrTranscript : deployModel.Val (transcriptTy schnorrDerived.unitTy) :=
  (schnorrDerived.transcriptOf deployModel schnorrLines (schnorrStatementOf 13)
    (schnorrView 9)).get schnorr_transcript_made

/-- The request of that path's draw: where the path arrives after the commitment
(`schnorr_path_arrives`). -/
noncomputable def schnorrRequest : ROp deployModel :=
  .own (.request idealServiceKey) [0] (Telling.askedAt Lines.tells ⟨[], ⟨13⟩⟩)
    [bytesTy, transcriptTy schnorrDerived.unitTy]
    (.cons (labelValue deployModel schnorrDerived.session schnorrDerived.sessionBytes)
      (.cons schnorrTranscript .nil))
    (.seq schnorrDerived.unitTy (some 1))

/-- **The path of the verifier that is given the commitment `9` arrives at that request**:
by an evaluation of the path (`Process.pathBy`). -/
theorem schnorr_path_arrives :
    (Process.pathBy verifierReplies schnorrVerifier 1).2 = .asks schnorrRequest := by
  kernel_rfl

/-- That path, as a path of the verifier. -/
theorem schnorr_path :
    Process.Path schnorrVerifier (Process.pathBy verifierReplies schnorrVerifier 1).1
      (.asks schnorrRequest) := by
  have made := Process.pathBy_path verifierReplies schnorrVerifier 1
  rw [schnorr_path_arrives] at made
  exact made

/-- What the verifier has seen along that path: the commitment. -/
theorem schnorr_path_seen :
    Lines.seenAlong deployModel schnorrLines (Process.pathBy verifierReplies schnorrVerifier 1).1 =
      [.message commitmentSite dPoint (9 : Nat)] := by
  kernel_rfl

/-- The automaton allows that request after the commitment `9`, at the statement `13`. -/
theorem schnorr_request_asked :
    schnorrDerived.asksOf deployModel schnorrLines (schnorrStatementOf 13) idealServiceKey
      Lines.tells [.message commitmentSite dPoint (9 : Nat)] schnorrRequest := by
  intro at_ found
  have found' : some (⟨[], ⟨13⟩⟩ : Occurrence) = some at_ :=
    (Lines.coinOf_under Lines.tells ⟨[], ⟨13⟩⟩).symm.trans found
  cases found'
  exact ⟨rfl, rfl, schnorr_view_placed 9,
    schnorrTranscript, (Option.some_get schnorr_transcript_made).symm, rfl⟩

/-- **That request names the statement `13` and the commitment `9`**: a statement of the
entry's types and a view, with values that cross, from which the automaton allows it, are
that statement and that view. `Lines.Derived.asksOf_injective` at the record. -/
theorem schnorr_request_names {statement : List ((τ : deployVocab.Ty) × deployModel.Val τ)}
    (types : statement.map (·.1) =
      statementOf schnorrLines.entry schnorrLines.prover schnorrLines.verifier)
    (crosses : ∀ input, input ∈ statement → Ty.Crosses deployModel.toCarriers input.1 input.2)
    {q : List (Lines.Seen deployModel)}
    (asks : schnorrDerived.asksOf deployModel schnorrLines statement idealServiceKey Lines.tells
      q schnorrRequest)
    (valid : ∀ seen, seen ∈ Lines.Seen.afterDraw deployModel q ⟨[], ⟨13⟩⟩ 1 →
      seen.Crosses deployModel) :
    statement = schnorrStatementOf 13 ∧
      Lines.Seen.afterDraw deployModel q ⟨[], ⟨13⟩⟩ 1 = schnorrView 9 :=
  Lines.Derived.asksOf_injective schnorr_some schnorr_units_lawful types
    (schnorr_statement_types 13) crosses (schnorr_statement_crosses 13 (by decide))
    (Lines.coinOf_under Lines.tells ⟨[], ⟨13⟩⟩) (Lines.coinOf_under Lines.tells ⟨[], ⟨13⟩⟩)
    asks schnorr_request_asked valid (schnorr_view_crosses 9 (by decide))

/-- **A run of the Schnorr verifier that asks with the operands of that path's question has
the statement `13` and has seen the commitment `9`**: at any part of inputs whose statement
crosses, on any path of replies that arrives at a request at a draw's occurrence with those
operands, where the messages that it has seen cross. `Lines.Derived.verifier_question_names`
at the record, against the path that is given the commitment `9`. -/
theorem schnorr_runs_with_one_question
    {ins' : HList (RV deployModel schnorrLines.verifier) schnorrLines.entry.ins}
    (crosses' : ∀ input, input ∈ statementValues deployModel schnorrLines.verifier
        schnorrLines.prover schnorrLines.verifier ins' →
      Ty.Crosses deployModel.toCarriers input.1 input.2)
    {steps' : List (Process.Step (RSig deployModel))} {asked' : Key} {hearers' : List Role}
    {at'' at_' : Occurrence} {τ'' : deployVocab.Ty}
    (path' : Process.Path
      (schnorrLines.constructedVerifier deployModel (.asked idealServiceKey) ins')
      steps'
      (.asks (.own (.request asked') hearers' at''
        [bytesTy, transcriptTy schnorrDerived.unitTy]
        (.cons (labelValue deployModel schnorrDerived.session schnorrDerived.sessionBytes)
          (.cons schnorrTranscript .nil))
        τ'')))
    (draw' : Lines.coinOf Lines.tells at'' = some at_')
    (valid' : ∀ seen, seen ∈ Lines.Seen.afterDraw deployModel
        (Lines.seenAlong deployModel schnorrLines steps') at_' (Lines.countOf τ'') →
      seen.Crosses deployModel) :
    statementValues deployModel schnorrLines.verifier schnorrLines.prover schnorrLines.verifier
        ins' = schnorrStatementOf 13 ∧
      Lines.Seen.afterDraw deployModel (Lines.seenAlong deployModel schnorrLines steps') at_'
        (Lines.countOf τ'') = schnorrView 9 := by
  have seen : Lines.Seen.afterDraw deployModel
      (Lines.seenAlong deployModel schnorrLines
        (Process.pathBy verifierReplies schnorrVerifier 1).1) ⟨[], ⟨13⟩⟩
      (Lines.countOf (.seq schnorrDerived.unitTy (some 1))) = schnorrView 9 := by
    rw [schnorr_path_seen]
    rfl
  have crosses : ∀ input, input ∈ schnorrStatement →
      Ty.Crosses deployModel.toCarriers input.1 input.2 := by
    rw [schnorr_verifier_statement]
    exact schnorr_statement_crosses 13 (by decide)
  have named := Lines.Derived.verifier_question_names schnorr_some schnorr_units_lawful
    idealServiceKey crosses crosses' schnorr_path path'
    (Lines.coinOf_under Lines.tells ⟨[], ⟨13⟩⟩)
    draw' (by rw [seen]; exact schnorr_view_crosses 9 (by decide)) valid'
  exact ⟨named.1.symm.trans schnorr_verifier_statement, named.2.symm.trans seen⟩

/-! ## Two draws: the second question has the first response -/

theorem blocks_derived : blocksLines.derived.isSome = true := by kernel_rfl

/-- What the record of the two blocks holds of its transcript. -/
noncomputable def blocksDerived : blocksLines.DerivedPart :=
  blocksLines.derived.get blocks_derived

theorem blocks_some : blocksLines.derived = some blocksDerived :=
  (Option.some_get blocks_derived).symm

/-- The statement that the verifier of the two blocks has at the fixture's inputs. -/
noncomputable def blocksStatement : List ((τ : deployVocab.Ty) × deployModel.Val τ) :=
  statementValues deployModel blocksLines.verifier blocksLines.prover blocksLines.verifier
    (hideAll deployModel blocksLines.verifier blocksValues)

/-- The verifier of the two blocks under its own lines, in the asked world. -/
noncomputable def blocksVerifier :=
  blocksLines.constructedVerifier deployModel (.asked idealServiceKey)
    (hideAll deployModel blocksLines.verifier blocksValues)

/-- **The verifier of the two blocks asks each draw with the transcript of the statement and
of everything that it has got from the prover**, on every path of replies. -/
theorem blocks_verifier_asks :
    Process.Follows (fun _ _ => True)
      (blocksDerived.asksOf deployModel blocksLines blocksStatement idealServiceKey Lines.tells)
      (Lines.seenAfter deployModel blocksLines.prover Lines.tells)
      (fun _ _ => True) (fun _ _ => True) [] blocksVerifier :=
  Lines.Derived.verifier_asks blocks_some idealServiceKey _

/-- Whether a path is in the second block. -/
def inSecondBlock (path : List Frame) : Bool :=
  path.any fun frame =>
    match frame with
    | .iteration _ number => number == 1
    | _ => false

/-- The replies along one path of that verifier: in the first block the commitment `12`, the
service's unit `9` and the response `2`; in the second `18`, `8` and `5`. They are the values
of the fixture's run where the coins are derived (`blocksSent`). -/
def blocksReplies : (op : ROp deployModel) → Option ((RSig deployModel).Reply op)
  | .get _ _ at_ τ =>
      match τ with
      | .nominal .point => some (if inSecondBlock at_.path then 18 else 12 : Nat)
      | .nominal .scalar => some (if inSecondBlock at_.path then 5 else 2 : Nat)
      | _ => none
  | .own (.request _) _ at_ _ _ τ =>
      match τ with
      | .seq (.fin 256) (some 1) => some [if inSecondBlock at_.path then 8 else 9]
      | _ => none
  | .own (.coin _) _ _ _ _ _ => none
  | .give .. => some ()
  | .hear .. => none
  | .begin _ => some 0
  | .settle _ => some ()

/-- The sites of a block's commitment, challenge and response: the callee's, through the
application that both blocks are under. -/
def blockCommitment : Site := ⟨[⟨2730⟩], ⟨2712⟩⟩
def blockChallenge : Site := ⟨[⟨2730⟩], ⟨2713⟩⟩
def blockResponse : Site := ⟨[⟨2730⟩], ⟨2716⟩⟩

/-- What the verifier has got at the first draw, and at the second: the second has the first
block's response. -/
def blocksFirstView : List (Lines.Seen deployModel) :=
  [.message blockCommitment dPoint (12 : Nat), .coin blockChallenge 1]
def blocksSecondView : List (Lines.Seen deployModel) :=
  [.message blockCommitment dPoint (12 : Nat), .coin blockChallenge 1,
    .message blockResponse dScalar (2 : Nat), .message blockCommitment dPoint (18 : Nat),
    .coin blockChallenge 1]

/-- **On that path the verifier returns, and what it has got is both blocks in order**: one
site more than once, told apart by the order. -/
theorem blocks_verifier_view :
    (Process.walk blocksReplies
      (Lines.seenAfter deployModel blocksLines.prover Lines.tells)
      blocksVerifier 64 []).map (fun out => (out.1, out.2.toBool)) =
        some (blocksSecondView ++ [.message blockResponse dScalar (5 : Nat)], true) := by
  kernel_rfl

/-- The transcripts of the statement and of the two views are defined. -/
theorem blocks_transcripts_made :
    (blocksDerived.transcriptOf deployModel blocksLines blocksStatement
        blocksFirstView).isSome = true ∧
      (blocksDerived.transcriptOf deployModel blocksLines blocksStatement
        blocksSecondView).isSome = true := by
  constructor <;> kernel_rfl

/-- The occurrence of a block's challenge. -/
def blockChallengeAt (block : Nat) : Occurrence :=
  ⟨[.application ⟨2730⟩, .iteration ⟨2700⟩ block], ⟨2713⟩⟩

/-- **The two questions on that path**, read off the run: at the first draw the transcript of
the statement and the first commitment; at the second, of the statement, the first commitment,
the first challenge's coin, **the first response**, and the second commitment. The first
response is the last message of a block, which a draw follows in the next block. -/
theorem blocks_verifier_questions :
    (Process.walk blocksReplies askedAfter blocksVerifier 64 []).map (·.1) =
      (blocksDerived.transcriptOf deployModel blocksLines blocksStatement blocksFirstView).bind
        fun first =>
          (blocksDerived.transcriptOf deployModel blocksLines blocksStatement
            blocksSecondView).map fun second =>
            [(idealServiceKey, Telling.askedAt Lines.tells (blockChallengeAt 0),
                ⟨[bytesTy, transcriptTy blocksDerived.unitTy],
                  .cons (labelValue deployModel blocksDerived.session blocksDerived.sessionBytes)
                    (.cons first .nil)⟩),
              (idealServiceKey, Telling.askedAt Lines.tells (blockChallengeAt 1),
                ⟨[bytesTy, transcriptTy blocksDerived.unitTy],
                  .cons (labelValue deployModel blocksDerived.session blocksDerived.sessionBytes)
                    (.cons second .nil)⟩)] := by
  kernel_rfl

/-- That path, to its end, has two requests at a draw's occurrence. -/
theorem blocks_path_draws :
    ((Process.pathBy blocksReplies blocksVerifier 64).1.filter
      (Lines.drawRequest deployModel Lines.tells)).length = 2 := by
  kernel_rfl

/-- **No two of them carry the same operands**: `Lines.Derived.verifier_questions_nodup` at
that path. -/
theorem blocks_questions_apart :
    (((Process.pathBy blocksReplies blocksVerifier 64).1.filter
      (Lines.drawRequest deployModel Lines.tells)).map
        (Lines.requestOperands deployModel)).Nodup := by
  have path := Process.pathBy_path blocksReplies blocksVerifier 64
  exact Lines.Derived.verifier_questions_nodup blocks_some idealServiceKey path

/-- The entries of the two transcripts: two after the statement's, and five. What the theorem
tells two questions of one path apart by. -/
theorem blocks_transcripts_lengths :
    ((blocksDerived.transcriptOf deployModel blocksLines blocksStatement blocksFirstView).map
        List.length,
      (blocksDerived.transcriptOf deployModel blocksLines blocksStatement blocksSecondView).map
        List.length) =
      ((blocksDerived.transcriptOf deployModel blocksLines blocksStatement []).map (·.length + 2),
        (blocksDerived.transcriptOf deployModel blocksLines blocksStatement []).map
          (·.length + 5)) := by
  kernel_rfl

/-! ## The question names the scheme -/

/-- A declaration that has lines over the fixtures' program resolves to them. -/
theorem resolves_of_linesOf {declaration : Declaration} {L : Lines deployVocab}
    (found : linesOf declaration = some L) :
    Declaration.resolve deployEncoder admittedSuite declaration = .ok (some L) := by
  unfold linesOf at found
  cases resolved : Declaration.resolve deployEncoder admittedSuite declaration with
  | error refusal => rw [resolved] at found; cases found
  | ok lines =>
      rw [resolved] at found
      cases lines with
      | none => cases found
      | some L' => cases found; rfl

theorem schnorr_resolved :
    Declaration.resolve deployEncoder admittedSuite schnorrDecl = .ok (some schnorrLines) :=
  resolves_of_linesOf (by unfold schnorrLines; exact (Option.some_get _).symm)

theorem blocks_resolved :
    Declaration.resolve deployEncoder admittedSuite blocksAppliedDecl = .ok (some blocksLines) :=
  resolves_of_linesOf (by unfold blocksLines; exact (Option.some_get _).symm)

/-- **The Schnorr record's session names the Schnorr declaration**: a declaration that
resolves, against any program, to a record that starts its transcript on the same bytes is
that declaration. `Declaration.resolve_session_names` at the record. -/
theorem schnorr_session_names {a : Admitted deployVocab} {declaration : Declaration}
    {L : Lines deployVocab} (resolved : Declaration.resolve deployEncoder a declaration = .ok (some L))
    {d : L.DerivedPart} (some_ : L.derived = some d)
    (same : d.session = schnorrDerived.session) : declaration = schnorrDecl :=
  (Declaration.resolve_session_names deployEncoder deployEncoder_injective resolved
    schnorr_resolved some_ schnorr_some same).1

/-- **The two records ask with different sessions**: the Schnorr scheme and the scheme of two
blocks are two declarations. -/
theorem schnorr_and_blocks_sessions_differ : schnorrDerived.session ≠ blocksDerived.session :=
  fun same =>
    absurd (schnorr_session_names blocks_resolved blocks_some same.symm) (by decide)

/-- **So the request of the Schnorr path is none that the record of two blocks asks**: its
automaton allows that request from no statement and no view. `Lines.Derived.asksOf_session`
at the two records. -/
theorem schnorr_request_is_not_of_the_blocks
    (statement : List ((τ : deployVocab.Ty) × deployModel.Val τ))
    (q : List (Lines.Seen deployModel)) :
    ¬ blocksDerived.asksOf deployModel blocksLines statement idealServiceKey Lines.tells q
      schnorrRequest :=
  fun asks =>
    schnorr_and_blocks_sessions_differ
      (Lines.Derived.asksOf_session (Lines.coinOf_under Lines.tells ⟨[], ⟨13⟩⟩)
        (Lines.coinOf_under Lines.tells ⟨[], ⟨13⟩⟩) schnorr_request_asked asks)

/-- **No run of the verifier of two blocks, in the asked world, arrives at a request at a
draw's occurrence with the operands of the Schnorr path's question**: at any inputs and on
any path of replies. Nothing is said of a request at another occurrence.
`Declaration.question_names_scheme` at the two records. -/
theorem blocks_never_ask_the_schnorr_question
    {ins' : HList (RV deployModel blocksLines.verifier) blocksLines.entry.ins}
    {steps' : List (Process.Step (RSig deployModel))} {asked' : Key} {hearers' : List Role}
    {at'' at_' : Occurrence} {τ'' : deployVocab.Ty}
    (path' : Process.Path
      (blocksLines.constructedVerifier deployModel (.asked idealServiceKey) ins')
      steps'
      (.asks (.own (.request asked') hearers' at''
        [bytesTy, transcriptTy schnorrDerived.unitTy]
        (.cons (labelValue deployModel schnorrDerived.session schnorrDerived.sessionBytes)
          (.cons schnorrTranscript .nil))
        τ'')))
    (draw' : Lines.coinOf Lines.tells at'' = some at_') : False :=
  absurd
    (Declaration.question_names_scheme deployEncoder deployEncoder_injective schnorr_resolved
      blocks_resolved schnorr_some blocks_some schnorr_path path'
      (Lines.coinOf_under Lines.tells ⟨[], ⟨13⟩⟩) draw').1
    (by decide)

/-! ## One entry under two application contexts -/

theorem appCtx_resolves : (linesOf schnorrAppCtxDecl).isSome = true := by decide +kernel

/-- The record of the Schnorr scheme declared with an application context. -/
@[irreducible] noncomputable def appCtxLines : Lines deployVocab :=
  (linesOf schnorrAppCtxDecl).get appCtx_resolves

theorem appCtx_resolved :
    Declaration.resolve deployEncoder admittedSuite schnorrAppCtxDecl = .ok (some appCtxLines) :=
  resolves_of_linesOf (by unfold appCtxLines; exact (Option.some_get _).symm)

theorem appCtx_derived : appCtxLines.derived.isSome = true := by kernel_rfl

/-- What that record holds of its transcript. -/
noncomputable def appCtxDerived : appCtxLines.DerivedPart :=
  appCtxLines.derived.get appCtx_derived

theorem appCtx_some : appCtxLines.derived = some appCtxDerived :=
  (Option.some_get appCtx_derived).symm

/-- **One declaration under two application contexts asks with two sessions**, by an
evaluation of the two records' bytes and not by the theorem: the two declarations differ in
their application contexts alone (one key, one entry, one suite, one layout), so a session
that left the context out would be one. -/
theorem schnorr_and_application_sessions_differ :
    decide (schnorrDerived.session = appCtxDerived.session) = false := by
  kernel_rfl

/-- And by the theorem: a declaration whose record starts on the Schnorr record's session is
the Schnorr declaration, which the one with an application context is not. -/
theorem application_session_is_not_schnorrs : appCtxDerived.session ≠ schnorrDerived.session :=
  fun same => absurd (schnorr_session_names appCtx_resolved appCtx_some same) (by decide)

end Zkc.Core.Tests.Deployment
