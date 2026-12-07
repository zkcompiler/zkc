module

public import Zkc.Core.Meaning.Events
public import Zkc.Core.Process.Channel

@[expose] public section

/-!
The ideal service of a commitment, on the reader's side.

A role that reads oracles holds tokens and never a table. At the stage where nothing is yet
committed by a hash, the tables are kept for it by a service: a channel under the role
(`idealService`) that gets a table beside each token, keeps it under the token, hands the role
the token alone, and answers a check of an opening by comparing it with the kept table. A check
has no reply that says it failed: the service stops the role with reason `reject`.

`CommitmentTables` is what the service reads of a commitment: the configurations and digests
of its tokens, its tables, its openings, which requests are checks (`opened`) and the one value
that acknowledges a check (`ack`). `Tokens` is how tokens stand in the role's messages and in
its statement. `written` is the role under the service, from the tables beside the statement's
input tokens; it is the reader that a statement about the stage before commitment speaks of.
`ChecksKnown` says that every check of a process is on a token that it was given or got.

Nothing here names a hash or a probability. The statement that a reader committed by a hash is
as sound as `written`, up to the module's extraction bound, is in the formal package
(`ZkcFormal/Committed/Statement.lean`), whose commitment module extends `CommitmentTables`.
-/

namespace Zkc.Core

section
variable {V : Vocabulary}

/-- **What the ideal service reads of a commitment module.** The configurations and digests of
its tokens, the tables that are committed, and its openings: which token an opening is on
(`names`) and whether it agrees with a table (`agrees`). A role's requests that are checks are
openings (`opened`); a check that passes is acknowledged by the one value of the reply's type
(`ack`). -/
structure CommitmentTables (M : Model V) where
  Cfg : Type
  Digest : Type
  decCfg : DecidableEq Cfg
  decDigest : DecidableEq Digest
  Table : Type
  decTable : DecidableEq Table
  Opening : Type
  names : Opening → Cfg × Digest
  agrees : Opening → Table → Bool
  opened : (service : Key) → (ins : List V.Ty) → HList M.Val ins → Option Opening
  ack : (τ : V.Ty) → Option (M.Val τ)

attribute [instance] CommitmentTables.decCfg CommitmentTables.decDigest CommitmentTables.decTable

variable {M : Model V} {Ins InsW Out : Type}

/-- The tables that the ideal service keeps, by token. -/
abbrev CommitmentTables.Kept (S : CommitmentTables M) : Type := List ((S.Cfg × S.Digest) × S.Table)

/-- The table kept under a token. -/
def CommitmentTables.Kept.table {S : CommitmentTables M} (kept : S.Kept) (token : S.Cfg × S.Digest) : Option S.Table :=
  (kept.find? fun e => decide (e.1 = token)).map (·.2)

/-- **How tokens stand in the reader's messages and statement.** A message type that is a token
has a configuration; its value has a digest. Where the committed reader gets a token the written
reader gets a value of the type `pair`, a table and the token. The written statement is the
committed one with a table beside each input token (`beside`, `forget`, `first`); `inputs`
lists the input tokens. A pair is made from any table and a token, is valid where the token is,
and splits back (`mkPair`): without this a model in which no pair is valid makes the written
verifier stop at its first token and the theorem false. The written statement reads the tables
at the input tokens only (`beside_inputs`): were it to read the extraction of a token that is no
input, that extraction would be taken at the end of the run, after the adversary has seen the
reader's coins, and the theorem would be false. A type is a pair of at most one token type, and
which one is decided (`unpair`); a split of a valid pair is valid. -/
structure CommitmentTables.Tokens (S : CommitmentTables M) (Ins InsW : Type) where
  config : V.Ty → Option S.Cfg
  digest : (τ : V.Ty) → M.Val τ → S.Digest
  pair : V.Ty → V.Ty
  split : (τ : V.Ty) → M.Val (pair τ) → S.Table × M.Val τ
  mkPair : (τ : V.Ty) → S.Table → M.Val τ → M.Val (pair τ)
  split_mkPair : ∀ τ table x, split τ (mkPair τ table x) = (table, x)
  valid_mkPair : ∀ τ table x, M.Valid τ x → M.Valid (pair τ) (mkPair τ table x)
  valid_split : ∀ τ y, M.Valid (pair τ) y → M.Valid τ (split τ y).2
  unpair : V.Ty → Option V.Ty
  unpair_iff : ∀ σ τ, unpair σ = some τ ↔ σ = pair τ
  inputs : Ins → List (S.Cfg × S.Digest)
  forget : InsW → Ins
  first : InsW → S.Kept
  beside : Ins → (S.Cfg × S.Digest → S.Table) → InsW
  forget_beside : ∀ ins tables, forget (beside ins tables) = ins
  first_beside : ∀ ins tables,
    first (beside ins tables) = (inputs ins).map fun token => (token, tables token)
  beside_inputs : ∀ ins tables tables',
    (∀ token ∈ inputs ins, tables token = tables' token) → beside ins tables = beside ins tables'

/-- **The reader's side of the ideal service**, a channel under the reader. Where the reader
gets a token, the service gets the pair below, keeps the table under the token (a second,
different table under one token stops the run) and hands the reader the token alone. A request
that is a check is served in place by comparing with the kept table: it is acknowledged, or the
service stops the reader with reason `reject`. Nothing else is touched. -/
def CommitmentTables.idealService (S : CommitmentTables M) (I : S.Tokens Ins InsW) :
    Channel (RSig M) (RSig M) Stop S.Kept where
  clause
    | .get kind giver at_ τ, kept =>
        match I.config τ with
        | none => .call (.get kind giver at_ τ) fun x => .done (x, kept)
        | some cfg => .call (.get kind giver at_ (I.pair τ)) fun x =>
            match kept.table (cfg, I.digest τ (I.split τ x).2) with
            | none =>
                .done ((I.split τ x).2,
                  ((cfg, I.digest τ (I.split τ x).2), (I.split τ x).1) :: kept)
            | some table =>
                if table = (I.split τ x).1 then .done ((I.split τ x).2, kept)
                else .halt (.declared .reject at_)
    | .own (.request service) hearers at_ ins payload τ, kept =>
        match S.opened service ins payload, S.ack τ with
        | some opening, some unit =>
            match kept.table (S.names opening) with
            | some table =>
                if S.agrees opening table then .done (unit, kept)
                else .halt (.declared .reject at_)
            | none => .halt (.declared .reject at_)
        | _, _ =>
            .call (.own (.request service) hearers at_ ins payload τ) fun x => .done (x, kept)
    | .own (.coin law) hearers at_ ins payload τ, kept =>
        .call (.own (.coin law) hearers at_ ins payload τ) fun x => .done (x, kept)
    | .give kind getters at_ τ value, kept =>
        .call (.give kind getters at_ τ value) fun x => .done (x, kept)
    | .hear kind owner at_ τ, kept => .call (.hear kind owner at_ τ) fun x => .done (x, kept)
    | .begin at_, kept => .call (.begin at_) fun x => .done (x, kept)
    | .settle at_, kept => .call (.settle at_) fun x => .done (x, kept)

/-- **The written verifier**: the committed reader under the ideal service, from the tables
beside the statement's input tokens. -/
def CommitmentTables.written (S : CommitmentTables M) (I : S.Tokens Ins InsW)
    (reader : Ins → Program M Out) :
    InsW → Program M Out :=
  fun insw => ((S.idealService I).run (reader (I.forget insw)) (I.first insw)).map (·.1)

/-- A message that the reader gets and that is a token. -/
def CommitmentTables.Tokens.isToken {S : CommitmentTables M} (I : S.Tokens Ins InsW) : ROp M → Bool
  | .get _ _ _ τ => (I.config τ).isSome
  | _ => false

/-- A message that the reader gets at a type that is a pair. The committed reader gets none:
a pair is a type of the written stage. Were it to get one, two keys of the committed table
(a token, and a plain message that is a pair) could be one key of the written table. -/
def CommitmentTables.Tokens.isPair {S : CommitmentTables M} (I : S.Tokens Ins InsW) : ROp M → Bool
  | .get _ _ _ τ => (I.unpair τ).isSome
  | _ => false

/-- The check that an effect is, if it is one. -/
def CommitmentTables.checkOf (S : CommitmentTables M) : ROp M → Option S.Opening
  | .own (.request service) _ _ ins payload _ => S.opened service ins payload
  | _ => none

/-- The token that a reply brings, where the effect gets a message that is a token. -/
def CommitmentTables.Tokens.gotToken {S : CommitmentTables M} (I : S.Tokens Ins InsW) :
    (op : ROp M) → (RSig M).Reply op → List (S.Cfg × S.Digest)
  | .get _ _ _ τ, x => ((I.config τ).map fun cfg => (cfg, I.digest τ x)).toList
  | _, _ => []

/-- **Every check of a process is on a token that it was given or got**: on `known`, to which a
token joins when the process gets it. A reader that checks an opening on a token from nowhere
(a constant) passes at `committed` and is stopped by the ideal service, which keeps no table
for it; the theorem is false without this. For a produced program it is what sealing gives. -/
inductive CommitmentTables.Tokens.ChecksKnown {S : CommitmentTables M} (I : S.Tokens Ins InsW)
    {A : Type} :
    List (S.Cfg × S.Digest) → Program M A → Prop
  | done (known : List (S.Cfg × S.Digest)) (a : A) : ChecksKnown I known (.done a)
  | halt (known : List (S.Cfg × S.Digest)) (why : Stop) : ChecksKnown I known (.halt why)
  | call (known : List (S.Cfg × S.Digest)) (op : ROp M) (k : (RSig M).Reply op → Program M A)
      (here : ∀ opening, S.checkOf op = some opening → S.names opening ∈ known)
      (rest : ∀ reply, ChecksKnown I (known ++ I.gotToken op reply) (k reply)) :
      ChecksKnown I known (.call op k)

end

end Zkc.Core
