import Zkc.Tests.Core.Deployment.LineEveryPath
import Zkc.Core.Scheme.LinesQuestion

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
  the verifier has got at the end is the commitment, the challenge's coin with one draw and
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
(`schnorr_request_names`).

A coin with more than one draw and a coin whose plan asks nothing have no instance. The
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
    obtain ⟨leaves, _, _, _⟩ := schnorrLines.derived_covered schnorr_some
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
one draw of one unit. -/
def schnorrView (commitment : Nat) : List (Lines.Seen deployModel) :=
  [.message commitmentSite dPoint commitment, .coin challengeSite [1]]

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
type that the table of what is absorbed has, the challenge's coin at a site with a plan. -/
theorem schnorr_view_placed (commitment : Nat) :
    ∀ seen, seen ∈ schnorrView commitment →
      schnorrDerived.Placed deployModel schnorrLines seen := by
  intro seen inside
  rcases List.mem_cons.mp inside with rfl | later
  · show (schnorrDerived.absorbed.find (Slot.ofSite commitmentSite) dPoint).isSome = true
    kernel_rfl
  · cases List.mem_singleton.mp later
    have planned : (schnorrDerived.derived.any fun entry =>
        decide (entry.1.site = challengeSite)) = true := by kernel_rfl
    obtain ⟨entry, at_, decided⟩ := List.any_eq_true.mp planned
    exact ⟨entry, at_, of_decide_eq_true decided⟩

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
  underRoles
    (schnorrLines.verifierLines deployModel (.asked idealServiceKey)
      (hideAll deployModel schnorrLines.verifier schnorrValues))
    (roleMeaning deployModel schnorrLines.admitted.program schnorrLines.callee
      schnorrLines.verifier [] (hideAll deployModel schnorrLines.verifier schnorrValues))

/-- **The verifier of the Schnorr record asks each draw with the transcript of the statement
and of everything that it has got from the prover**, on every path of replies. -/
theorem schnorr_verifier_asks :
    Process.Follows (fun _ _ => True)
      (schnorrDerived.asksOf deployModel schnorrLines schnorrStatement idealServiceKey
        Lines.tells)
      (Lines.seenAfter deployModel schnorrLines.prover Lines.tellsVerifier Lines.tells)
      (fun _ _ => True) (fun _ _ => True) ([], false) schnorrVerifier :=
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
challenge's coin with one draw, and the response**: the unit `3` is the challenge `3`, and
`2^4 = 9 · 13^3`. The response comes after the draw and is in the view at the end only. -/
theorem schnorr_verifier_view :
    (Process.walk verifierReplies
      (Lines.seenAfter deployModel schnorrLines.prover Lines.tellsVerifier Lines.tells)
      schnorrVerifier 64 ([], false)).map (fun out => (out.1, out.2.toBool)) =
        some ((schnorrView 9 ++ [.message responseSite dScalar (4 : Nat)], false), true) := by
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
        [(idealServiceKey, Telling.drawAt Lines.tells ⟨[], ⟨13⟩⟩ 0,
          ⟨[bytesTy, transcriptTy schnorrDerived.unitTy],
            .cons (labelValue deployModel schnorrDerived.session schnorrDerived.sessionBytes)
              (.cons transcript .nil)⟩)] := by
  kernel_rfl

/-! ## The request names the statement and the view -/

/-- The transcript of the statement `13` and the view of the commitment `9`. -/
noncomputable def schnorrTranscript : deployModel.Val (transcriptTy schnorrDerived.unitTy) :=
  (schnorrDerived.transcriptOf deployModel schnorrLines (schnorrStatementOf 13)
    (schnorrView 9)).get schnorr_transcript_made

/-- A request with the service, the occurrence and the operands of that path's draw, which
`schnorr_verifier_question` reads off the run; its hearers and the type of its reply are
written here (the automaton reads no hearers, and the reply is one unit). -/
noncomputable def schnorrRequest : ROp deployModel :=
  .own (.request idealServiceKey) [] (Telling.drawAt Lines.tells ⟨[], ⟨13⟩⟩ 0)
    [bytesTy, transcriptTy schnorrDerived.unitTy]
    (.cons (labelValue deployModel schnorrDerived.session schnorrDerived.sessionBytes)
      (.cons schnorrTranscript .nil))
    (.seq schnorrDerived.unitTy (some 1))

/-- The automaton allows that request after the commitment `9`, at the statement `13`. -/
theorem schnorr_request_asked :
    schnorrDerived.asksOf deployModel schnorrLines (schnorrStatementOf 13) idealServiceKey
      Lines.tells ([.message commitmentSite dPoint (9 : Nat)], false) schnorrRequest := by
  intro at_ n found
  have found' : some ((⟨[], ⟨13⟩⟩ : Occurrence), 0) = some (at_, n) :=
    (Lines.drawOf_drawAt Lines.tells ⟨[], ⟨13⟩⟩ 0).symm.trans found
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found')
  exact ⟨rfl, rfl, ⟨[.message commitmentSite dPoint (9 : Nat)], [1], rfl, rfl⟩, schnorr_view_placed 9,
    schnorrTranscript, (Option.some_get schnorr_transcript_made).symm, rfl⟩

/-- **That request names the statement `13` and the commitment `9`**: a statement of the
entry's types and a view, with values that cross, from which the automaton allows it, are
that statement and that view. `Lines.Derived.asksOf_injective` at the record. -/
theorem schnorr_request_names {statement : List ((τ : deployVocab.Ty) × deployModel.Val τ)}
    (types : statement.map (·.1) =
      statementOf schnorrLines.entry schnorrLines.prover schnorrLines.verifier)
    (crosses : ∀ input, input ∈ statement → Ty.Crosses deployModel.toCarriers input.1 input.2)
    {q : List (Lines.Seen deployModel) × Bool}
    (asks : schnorrDerived.asksOf deployModel schnorrLines statement idealServiceKey Lines.tells
      q schnorrRequest)
    (valid : ∀ seen, seen ∈ (Lines.Seen.afterDraw deployModel q ⟨[], ⟨13⟩⟩ 0 1).1 →
      seen.Crosses deployModel) :
    statement = schnorrStatementOf 13 ∧
      (Lines.Seen.afterDraw deployModel q ⟨[], ⟨13⟩⟩ 0 1).1 = schnorrView 9 :=
  Lines.Derived.asksOf_injective schnorr_some schnorr_units_lawful types
    (schnorr_statement_types 13) crosses (schnorr_statement_crosses 13 (by decide))
    (Lines.drawOf_drawAt Lines.tells ⟨[], ⟨13⟩⟩ 0) asks schnorr_request_asked valid
    (schnorr_view_crosses 9 (by decide))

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
  underRoles
    (blocksLines.verifierLines deployModel (.asked idealServiceKey)
      (hideAll deployModel blocksLines.verifier blocksValues))
    (roleMeaning deployModel blocksLines.admitted.program blocksLines.callee
      blocksLines.verifier [] (hideAll deployModel blocksLines.verifier blocksValues))

/-- **The verifier of the two blocks asks each draw with the transcript of the statement and
of everything that it has got from the prover**, on every path of replies. -/
theorem blocks_verifier_asks :
    Process.Follows (fun _ _ => True)
      (blocksDerived.asksOf deployModel blocksLines blocksStatement idealServiceKey Lines.tells)
      (Lines.seenAfter deployModel blocksLines.prover Lines.tellsVerifier Lines.tells)
      (fun _ _ => True) (fun _ _ => True) ([], false) blocksVerifier :=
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
  [.message blockCommitment dPoint (12 : Nat), .coin blockChallenge [1]]
def blocksSecondView : List (Lines.Seen deployModel) :=
  [.message blockCommitment dPoint (12 : Nat), .coin blockChallenge [1],
    .message blockResponse dScalar (2 : Nat), .message blockCommitment dPoint (18 : Nat),
    .coin blockChallenge [1]]

/-- **On that path the verifier returns, and what it has got is both blocks in order**: one
site more than once, told apart by the order. -/
theorem blocks_verifier_view :
    (Process.walk blocksReplies
      (Lines.seenAfter deployModel blocksLines.prover Lines.tellsVerifier Lines.tells)
      blocksVerifier 64 ([], false)).map (fun out => (out.1, out.2.toBool)) =
        some ((blocksSecondView ++ [.message blockResponse dScalar (5 : Nat)], false), true) := by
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
            [(idealServiceKey, Telling.drawAt Lines.tells (blockChallengeAt 0) 0,
                ⟨[bytesTy, transcriptTy blocksDerived.unitTy],
                  .cons (labelValue deployModel blocksDerived.session blocksDerived.sessionBytes)
                    (.cons first .nil)⟩),
              (idealServiceKey, Telling.drawAt Lines.tells (blockChallengeAt 1) 0,
                ⟨[bytesTy, transcriptTy blocksDerived.unitTy],
                  .cons (labelValue deployModel blocksDerived.session blocksDerived.sessionBytes)
                    (.cons second .nil)⟩)] := by
  kernel_rfl

end Zkc.Core.Tests.Deployment
