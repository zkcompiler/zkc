module

public import ZkcFormal.Transfer.Statement
public import Zkc.Core.Service.Ideal

@[expose] public section

/-!
The statement of the theorem of `committed`, over the definitions of the transfer
(`ZkcFormal/Transfer/Statement.lean`): a commitment module, the committed game and its record
of checkpoints, the event relative to the extraction, the module's extraction bound
(`Commitment.Extracts`) and the statement itself (`CommitStep`). The written verifier, which is
the committed reader under the ideal service, and the hypothesis on its checks are the core's
(`Zkc/Core/Service/Ideal.lean`); a commitment module extends what that service reads of one. `ZkcFormal/Committed.lean` proves it for every module.
-/


namespace ZkcFormal.Committed
open ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open scoped ENNReal

section Committed
variable {V : Vocabulary}

/-- **A commitment module, as the committed game sees it.** What the ideal service reads of
it (`CommitmentTables`: the configurations and digests of its tokens, the tables it extracts,
its openings), with a hash (queries and replies), an opening's check over the hash, and the
extractor. -/
structure Commitment (M : Model V) extends CommitmentTables M where
  Query : Type
  Reply : Type
  decQuery : DecidableEq Query
  sampleReply : SampleableType Reply
  check : Opening → OracleComp (Query →ₒ Reply) Bool
  /-- The extractor: a table from a hash log, a configuration and a digest (a hole filled). -/
  extract : List (Query × Reply) → Cfg → Digest → Table

attribute [instance] Commitment.decQuery Commitment.sampleReply

variable {M : Model V} {Ins : Type} {Code : Type} [Fintype Code] [Nonempty Code]
  {dec : Decoding M Code}

/-- The keys of the committed game's oracle: a key of the table, or a hash query. -/
abbrev CKey (T : KeyedTable M Ins dec) (S : Commitment M) : Type := T.Key ⊕ S.Query

/-- Its replies: a cell, or a hash reply. -/
abbrev CCell (T : KeyedTable M Ins dec) (S : Commitment M) : CKey T S → Type :=
  Sum.elim T.Cell fun _ => S.Reply

noncomputable instance (T : KeyedTable M Ins dec) (S : Commitment M) (k : CKey T S) :
    SampleableType (CCell T S k) :=
  match k with
  | .inl key => inferInstanceAs (SampleableType (T.Cell key))
  | .inr _ => inferInstanceAs (SampleableType S.Reply)

/-- The oracles of the committed game: uniform choices, the table, the hash. -/
abbrev cspec (T : KeyedTable M Ins dec) (S : Commitment M) : OracleSpec (ℕ ⊕ CKey T S) :=
  unifSpec + ofFn (CCell T S)

/-- A computation over the hash alone, asked in the committed game. -/
noncomputable def hashed (T : KeyedTable M Ins dec) (S : Commitment M) {A : Type}
    (oa : OracleComp (S.Query →ₒ S.Reply) A) : OracleComp (cspec T S) A :=
  simulateQ (⟨fun q =>
      (liftM ((cspec T S).query (.inr (.inr q))) : OracleComp (cspec T S) S.Reply)⟩ :
        QueryImpl (S.Query →ₒ S.Reply) (OracleComp (cspec T S))) oa

/-- The arms of the committed game: a cell is the table's, a private coin is fresh. -/
noncomputable def committedArms (T : KeyedTable M Ins dec) (S : Commitment M)
    (draws : LawDraws M) : Arms T (cspec T S) where
  cell key := (liftM ((cspec T S).query (.inr (.inl key))) : OracleComp (cspec T S) (T.Cell key))
  coin _ _ _ law operands payload τ :=
    match draws law operands payload τ with
    | some draw => some <$> liftComp draw (cspec T S)
    | none => pure none

/-- **One step of the committed game**: a request of the reader that is a check is the module's
check over the hash; where it passes the reader goes on with the acknowledgement, and where it
fails the run ends with no return (**a check has no reply**). Any other request is not
answered. Every other effect is the step's. -/
noncomputable def committedStep (T : KeyedTable M Ins dec) (S : Commitment M)
    (draws : LawDraws M) (ins : Ins) :
    (op : ROp M) → Feed M Code →
      OracleComp (cspec T S) (Option ((RSig M).Reply op × Feed M Code))
  | .own (.request service) _ _ operands payload τ, s =>
      match S.opened service operands payload, S.ack τ with
      | some opening, some unit => do
          let ok ← hashed T S (S.check opening)
          pure (if ok then some (unit, s) else none)
      | _, _ => pure none
  | op, s => step (committedArms T S draws) ins op s

variable {Out : Type}

/-- The reader's run in the committed game. -/
noncomputable def committedRun (T : KeyedTable M Ins dec) (S : Commitment M)
    (draws : LawDraws M) (reader : Ins → Program M Out) (ins : Ins)
    (messages : List ((τ : V.Ty) × M.Val τ)) : OracleComp (cspec T S) (Option (Out ⊕ Stop)) :=
  (fun r => r.map (·.1)) <$>
    ((simulateQ (⟨fun op s => OptionT.mk (committedStep T S draws ins op s)⟩ :
        QueryImpl (specOf (RSig M)) (GameM (cspec T S) M Code)) (embed (reader ins))).run
      ⟨messages, [], 0⟩).run

/-- **The record of checkpoints**: the hash log so far, and for each configuration and digest
that was marked, the log at its mark. -/
structure Record (S : Commitment M) where
  log : List (S.Query × S.Reply)
  marks : List ((S.Cfg × S.Digest) × List (S.Query × S.Reply))

/-- Mark the tokens that are not yet marked, at the log so far. -/
def Record.mark {S : Commitment M} (r : Record S) (tokens : List (S.Cfg × S.Digest)) : Record S :=
  tokens.foldl (fun r token =>
    if r.marks.any (fun m => decide (m.1 = token)) then r
    else { r with marks := (token, r.log) :: r.marks }) r

/-- **The extraction of a token**: the extractor on the log at its checkpoint, which is its
mark, or the end of the adversary's run where it has none. -/
def Record.extraction {S : Commitment M} (r : Record S) (token : S.Cfg × S.Digest) : S.Table :=
  S.extract (((r.marks.find? fun m => decide (m.1 = token)).map (·.2)).getD r.log) token.1 token.2

/-- **The adversary, watched**: a hash query joins the log; a query of the table marks the
tokens that its key holds (`holds` gives none for a key of a shape that the reader cannot
reach). -/
noncomputable def watch (T : KeyedTable M Ins dec) (S : Commitment M)
    (holds : T.Key → List (S.Cfg × S.Digest)) :
    QueryImpl (cspec T S) (StateT (Record S) (OracleComp (cspec T S))) :=
  ⟨fun
    | .inl n => liftM ((cspec T S).query (.inl n))
    | .inr (.inl key) => do
        modify fun r => r.mark (holds key)
        liftM ((cspec T S).query (.inr (.inl key)))
    | .inr (.inr q) => do
        let reply : S.Reply ← liftM ((cspec T S).query (.inr (.inr q)))
        modify fun r => { r with log := r.log ++ [(q, reply)] }
        pure reply⟩

/-- **The committed game**: the adversary under the watch, then the reader on what it gave;
the result is the statement, the extraction of each token, and the reader's ending. -/
noncomputable def committedGame (T : KeyedTable M Ins dec) (S : Commitment M)
    (draws : LawDraws M) (holds : T.Key → List (S.Cfg × S.Digest))
    (reader : Ins → Program M Out) (adversary : OracleComp (cspec T S) (Claim M Ins)) :
    OracleComp (cspec T S) (Ins × (S.Cfg × S.Digest → S.Table) × Option (Out ⊕ Stop)) := do
  let given ← (simulateQ (watch T S holds) adversary).run ⟨[], []⟩
  let ending ← committedRun T S draws reader given.1.1 given.1.2
  pure (given.1.1, given.2.extraction, ending)

/-- **The event of the committed game**: the statement with the extractions beside its digests
is valid and rejected, and the reader returns an output that is not lost on it. -/
def CommittedWins {S : Commitment M} {InsW : Type}
    (beside : Ins → (S.Cfg × S.Digest → S.Table) → InsW)
    (valid rejected : InsW → Prop) (lost : InsW → Out → Prop)
    (out : Ins × (S.Cfg × S.Digest → S.Table) × Option (Out ⊕ Stop)) : Prop :=
  valid (beside out.1 out.2.1) ∧ rejected (beside out.1 out.2.1) ∧
    ∃ a, out.2.2 = some (.inl a) ∧ ¬ lost (beside out.1 out.2.1) a

/-- A query of the table, of the committed game's oracle. -/
def isTableQuery {T : KeyedTable M Ins dec} {S : Commitment M} : ℕ ⊕ CKey T S → Bool
  | .inr (.inl _) => true
  | _ => false

/-- A query of the hash. -/
def isHashQuery {T : KeyedTable M Ins dec} {S : Commitment M} : ℕ ⊕ CKey T S → Bool
  | .inr (.inr _) => true
  | _ => false

/-- **Soundness at `committed`**: for every adversary of at most `Q` table queries and `Qh`
hash queries, the event has probability at most `ε Q Qh`. -/
def CommittedSound (T : KeyedTable M Ins dec) (S : Commitment M) (draws : LawDraws M)
    (holds : T.Key → List (S.Cfg × S.Digest)) {InsW : Type}
    (beside : Ins → (S.Cfg × S.Digest → S.Table) → InsW)
    (reader : Ins → Program M Out) (valid rejected : InsW → Prop) (lost : InsW → Out → Prop)
    (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (Q Qh : ℕ) (adversary : OracleComp (cspec T S) (Claim M Ins)),
    IsQueryBoundP adversary (isTableQuery ·) Q → IsQueryBoundP adversary (isHashQuery ·) Qh →
      Pr{let z ← randomOracleLoggedRun (committedGame T S draws holds reader adversary)}[
        CommittedWins beside valid rejected lost z.1.1] ≤ ε Q Qh

end Committed

section Written
variable {V : Vocabulary} {M : Model V} {Ins InsW Out : Type}

variable {Code : Type}

/-- The tokens of a statement and a view: the input tokens, then the view's messages that are
tokens, in order. -/
def tokensOf {S : Commitment M} (I : S.Tokens Ins InsW) (ins : Ins)
    (view : List (Seen M Code)) : List (S.Cfg × S.Digest) :=
  I.inputs ins ++ (messagesOf M view).filterMap fun e =>
    (I.config e.2.1).map fun cfg => (cfg, I.digest e.2.1 e.2.2)

/-- The oracles of a computation of the module's bound: uniform choices, the hash, and the
naming of a token (a checkpoint). -/
abbrev BKey (S : Commitment M) : Type := S.Query ⊕ (S.Cfg × S.Digest)

abbrev BCell (S : Commitment M) : BKey S → Type := Sum.elim (fun _ => S.Reply) fun _ => Unit

noncomputable instance (S : Commitment M) (k : BKey S) : SampleableType (BCell S k) :=
  match k with
  | .inl _ => inferInstanceAs (SampleableType S.Reply)
  | .inr _ => inferInstanceAs (SampleableType Unit)

abbrev bspec (S : Commitment M) : OracleSpec (ℕ ⊕ BKey S) := unifSpec + ofFn (BCell S)

/-- A computation over the hash alone, asked in the bound's game. -/
noncomputable def hashedB (S : Commitment M) {A : Type}
    (oa : OracleComp (S.Query →ₒ S.Reply) A) : OracleComp (bspec S) A :=
  simulateQ (⟨fun q =>
      (liftM ((bspec S).query (.inr (.inl q))) : OracleComp (bspec S) S.Reply)⟩ :
        QueryImpl (S.Query →ₒ S.Reply) (OracleComp (bspec S))) oa

/-- A computation of the bound, watched: a hash query joins the log, a naming marks the token
if it is not yet marked. -/
noncomputable def watchNames (S : Commitment M) :
    QueryImpl (bspec S) (StateT (Record S) (OracleComp (bspec S))) :=
  ⟨fun
    | .inl n => liftM ((bspec S).query (.inl n))
    | .inr (.inl q) => do
        let reply : S.Reply ← liftM ((bspec S).query (.inr (.inl q)))
        modify fun r => { r with log := r.log ++ [(q, reply)] }
        pure reply
    | .inr (.inr token) => do
        modify fun r => r.mark [token]
        liftM ((bspec S).query (.inr (.inr token)))⟩

/-- **The game of the module's bound**: a computation with the hash and its own randomness names
tokens as it goes and gives openings at the end; each opening is then checked. The result says
whether some opening on a named token is accepted and disagrees with the extraction at the
token's first naming. -/
noncomputable def extractionGame (S : Commitment M)
    (computation : OracleComp (bspec S) (List S.Opening)) : OracleComp (bspec S) Bool := do
  let given ← (simulateQ (watchNames S) computation).run ⟨[], []⟩
  let accepted ← given.1.filterM fun opening => hashedB S (S.check opening)
  pure (accepted.any fun opening =>
    given.2.marks.any (fun m => decide (m.1 = S.names opening)) &&
      !S.agrees opening (given.2.extraction (S.names opening)))

def isNaming {S : Commitment M} : ℕ ⊕ BKey S → Bool
  | .inr (.inr _) => true
  | _ => false

def isHashB {S : Commitment M} : ℕ ⊕ BKey S → Bool
  | .inr (.inl _) => true
  | _ => false

/-- **The module's extraction bound**: for every computation that names at most
`C` tokens and, with the checks of its openings, asks the hash at most `Qh` times, on every
path, the event has probability at most `ε C Qh`. -/
def Commitment.Extracts (S : Commitment M) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (C Qh : ℕ) (computation : OracleComp (bspec S) (List S.Opening)),
    IsQueryBoundP computation (isNaming ·) C →
    IsQueryBoundP (extractionGame S computation) (isHashB ·) Qh →
      Pr{let z ← randomOracleLoggedRun (extractionGame S computation)}[z.1.1 = true] ≤ ε C Qh

/-- **The theorem of `committed`, as a statement.** For a reader, a commitment
module with its extraction bound `εS`, and the way tokens stand in the reader's messages:
where the committed table's key determines its view; a statement has at most `inputs` input
tokens and the reader gets at most `sent` tokens on a path and no message at a pair's type;
the checkpoints are at the keys
that hold at most `inputs + sent` tokens (`holds`, which no key exceeds); every check of the
reader is on a token that it was given or got; its checks ask the hash at most `own` times;
and the written verifier is sound with `εw` for every table whose key determines its view;
the committed reader is sound with `εw Q + εS ((Q + 1) · (inputs + sent)) (Qh + own)`. -/
def CommitStep (S : Commitment M) : Prop :=
  ∀ (Ins InsW Out Code : Type) [Fintype Code] [Nonempty Code] (dec : Decoding M Code)
    (T : KeyedTable M Ins dec) (draws : LawDraws M) (I : S.Tokens Ins InsW)
    (holds : T.Key → List (S.Cfg × S.Digest)) (reader : Ins → Program M Out)
    (valid rejected : InsW → Prop) (lost : InsW → Out → Prop)
    (εw : ℕ → ℝ≥0∞) (εS : ℕ → ℕ → ℝ≥0∞) (inputs sent own : ℕ),
    T.Determines →
    (∀ ins, (I.inputs ins).length ≤ inputs) →
    (∀ ins, CountedAtMost (isToken I) sent (reader ins)) →
    (∀ ins, CountedAtMost (isPair I) 0 (reader ins)) →
    (∀ ins, ChecksKnown I (I.inputs ins) (reader ins)) →
    (∀ ins view s, holds (T.key ins view s) =
      if (tokensOf I ins view).length ≤ inputs + sent then tokensOf I ins view else []) →
    (∀ key, (holds key).length ≤ inputs + sent) →
    (∀ ins messages,
      IsQueryBoundP (committedRun T S draws reader ins messages) (isHashQuery ·) own) →
    (∀ Tw : KeyedTable M InsW dec, Tw.Determines →
      Sound Tw draws (S.written I reader) valid rejected lost εw) →
    S.Extracts εS →
    CommittedSound T S draws holds I.beside reader valid rejected lost
      fun Q Qh => εw Q + εS ((Q + 1) * (inputs + sent)) (Qh + own)

end Written

end ZkcFormal.Committed
