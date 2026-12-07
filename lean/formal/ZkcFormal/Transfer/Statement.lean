module

public import ZkcFormal.OracleProcess
public import ZkcFormal.Written.LawSamplers
public import ZkcFormal.Written.FiniteModel
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.QueryTracking.RandomOracle.ExpectedFreshQueryInfinite

@[expose] public section

/-!
The probability step, stated over any family of verifier processes
(`verifier : Ins → Program M Out`): the game, the event, soundness in the random oracle model,
the round-by-round judgment and the transfer (`TransferByCoins`).

The handler of the game takes two arms as a parameter (`Arms`): how a cell of the table is
asked and how a coin that nobody hears is drawn. The game of the statement draws such a coin
fresh (`plainArms`); the proof's game reads it from a cell of its own (`Cells.lean`).
-/


namespace ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open scoped ENNReal

/-! ## Readers -/

/-- A coin's reader: a value, a stop (`exhausted`), or read the next code. -/
inductive Reader (C : Type) (A : Type) where
  | done : A → Reader C A
  | stop : Reader C A
  | read : (C → Reader C A) → Reader C A

section Readers
variable {C : Type} {A : Type}

/-- A reader over fresh uniform codes: the value, or `none` for a stop. -/
def Reader.sample [SampleableType C] : Reader C A → ProbComp (Option A)
  | .done a => pure (some a)
  | .stop => pure none
  | .read k => do
      let c ← $ᵗ C
      (k c).sample

/-- The reads of a reader, at most. -/
inductive Reader.Within : ℕ → Reader C A → Prop
  | done (n : ℕ) (a : A) : Within n (.done a)
  | stop (n : ℕ) : Within n .stop
  | read (n : ℕ) (k : C → Reader C A) (each : ∀ c, Within n (k c)) : Within (n + 1) (.read k)

/-- A reader run on a list of codes: `none` for a stop or for codes that run out. -/
def Reader.runOn : Reader C A → List C → Option A
  | .done a, _ => some a
  | .stop, _ => none
  | .read _, [] => none
  | .read k, c :: rest => (k c).runOn rest

/-- The codes of a list that a reader reads: up to its value, its stop or the list's end. -/
def Reader.reads : Reader C A → List C → List C
  | .done _, _ => []
  | .stop, _ => []
  | .read _, [] => []
  | .read k, c :: rest => c :: (k c).reads rest

end Readers

section Process
variable {V : Vocabulary} (M : Model V)

/-- **An entry of the view**: a message that the verifier got, or a heard coin with its value
and the codes that its reader read. -/
inductive Seen (Code : Type) where
  | message (site : Site) (τ : V.Ty) (x : M.Val τ)
  | coin (site : Site) (τ : V.Ty) (x : M.Val τ) (read : List Code)

/-- **An entry of the view's skeleton**: a message with its value; a heard coin by its site
only (its value and what was read are the table's, not the adversary's). -/
inductive Shape where
  | message (site : Site) (τ : V.Ty) (x : M.Val τ)
  | coin (site : Site)

variable {M}

def Seen.shape {Code : Type} : Seen M Code → Shape M
  | .message site τ x => .message site τ x
  | .coin site _ _ _ => .coin site

variable (M)

/-- **A decoding of each heard coin**: at a coin's occurrence, law and type, a reader of codes;
and the codes that a coin can read at most, by site (its reach), which bounds every reader at
the site. -/
structure Decoding (Code : Type) where
  reader : Occurrence → V.LawKey → (τ : V.Ty) → Reader Code (M.Val τ)
  reach : Site → ℕ
  within : ∀ at_ law τ, (reader at_ law τ).Within (reach at_.site)

/-- **A keyed table**: a key for a heard coin from the statement, the view so far and the coin's
site; the key names its site, and its cell is the codes of the reach of the coin at that site.
What the key must determine is a separate hypothesis (`KeyedTable.Determines`). -/
structure KeyedTable (Ins : Type) {Code : Type} (dec : Decoding M Code) where
  Key : Type
  key : Ins → List (Seen M Code) → Site → Key
  site : Key → Site
  site_key : ∀ ins view s, site (key ins view s) = s

variable {M} in
/-- **The key determines the statement, the view's skeleton and the site**: the messages of the
view with their values and the sites of its heard coins, in order. -/
def KeyedTable.Determines {Ins Code : Type} {dec : Decoding M Code} (T : KeyedTable M Ins dec) :
    Prop :=
  ∀ ins ins' view view' s s', T.key ins view s = T.key ins' view' s' →
    ins = ins' ∧ view.map Seen.shape = view'.map Seen.shape ∧ s = s'

/-- The messages of a view, with their sites and values. -/
def messagesOf {Code : Type} : List (Seen M Code) → List (Site × (τ : V.Ty) × M.Val τ)
  | [] => []
  | .message site τ x :: rest => (site, ⟨τ, x⟩) :: messagesOf rest
  | .coin .. :: rest => messagesOf rest

variable {M} in
/-- A weaker hypothesis, which is not enough (`SameSite`): the key determines the statement,
the view's messages and the site, and nothing of the heard coins. -/
def KeyedTable.DeterminesMessages {Ins Code : Type} {dec : Decoding M Code}
    (T : KeyedTable M Ins dec) : Prop :=
  ∀ ins ins' view view' s s', T.key ins view s = T.key ins' view' s' →
    ins = ins' ∧ messagesOf M view = messagesOf M view' ∧ s = s'

/-- Keys are compared classically: a table is a parameter of a game's statement, and no game
is evaluated. -/
noncomputable instance KeyedTable.decEq {M : Model V} {Ins Code : Type} {dec : Decoding M Code}
    (T : KeyedTable M Ins dec) : DecidableEq T.Key :=
  Classical.decEq _

variable {M} {Ins : Type} {Code : Type} [Fintype Code] [Nonempty Code] {dec : Decoding M Code}

/-- The cell of a key: the codes of the reach at its site. -/
abbrev KeyedTable.Cell (T : KeyedTable M Ins dec) (key : T.Key) : Type :=
  Fin (dec.reach (T.site key)) → Code

noncomputable instance (T : KeyedTable M Ins dec) (key : T.Key) : SampleableType (T.Cell key) :=
  SampleableType.ofFintype _

/-- The oracles of the game: uniform choices, and the table. -/
abbrev KeyedTable.spec (T : KeyedTable M Ins dec) : OracleSpec (ℕ ⊕ T.Key) :=
  unifSpec + ofFn T.Cell

variable (M Code) in
/-- What the game keeps for the verifier: the prover's messages left, the view so far, and the
number of coins that nobody hears so far. -/
structure Feed where
  messages : List ((τ : V.Ty) × M.Val τ)
  view : List (Seen M Code)
  privates : ℕ

/-- **What a game supplies to the handler**: a cell of the table at a key, and a coin that
nobody hears (`none` when it has no sampler). -/
structure Arms (T : KeyedTable M Ins dec) {ι : Type} (spec : OracleSpec ι) where
  cell : (key : T.Key) → OracleComp spec (T.Cell key)
  coin : Ins → Feed M Code → Occurrence → V.LawKey → (operands : List V.Ty) →
    HList M.Val operands → (τ : V.Ty) → OracleComp spec (Option (M.Val τ))

variable {ι : Type} {spec : OracleSpec ι} {T : KeyedTable M Ins dec}

/-- The codes of a coin's cell: none at reach 0 (no query), else the cell at the key. -/
noncomputable def codesAt (arms : Arms T spec) (key : T.Key) (reach : ℕ) :
    OracleComp spec (List Code) :=
  if reach = 0 then pure [] else (List.ofFn ·) <$> arms.cell key

/-- **One step of the game**, for a statement: a message that the verifier gets is the next of
the given ones (nothing if there is none, if its type differs, or if it is not valid), and
joins the view; a heard coin is its reader on the codes of the cell at its key, and joins the
view with what was read; a coin that nobody hears is the arm's; what the verifier gives is
given; a beginning is `0` and an end is nothing, as `Program.plain` answers them. A request and
a coin that the verifier would hear are not answered. A reader's stop is the game's failure. -/
noncomputable def step (arms : Arms T spec) (ins : Ins) :
    (op : ROp M) → Feed M Code → OracleComp spec (Option ((RSig M).Reply op × Feed M Code))
  | .give .., s => pure (some ((), s))
  | .get _ _ at_ τ, s =>
      match s.messages with
      | [] => pure none
      | ⟨τ', x⟩ :: rest =>
          if same : τ' = τ then
            haveI := Classical.propDecidable (M.Valid τ (same ▸ x))
            if M.Valid τ (same ▸ x) then
              pure (some (same ▸ x,
                { s with messages := rest, view := s.view ++ [.message at_.site τ (same ▸ x)] }))
            else pure none
          else pure none
  | .own (.coin law) [] at_ operands payload τ, s =>
      (fun drawn => drawn.map fun value => (value, { s with privates := s.privates + 1 })) <$>
        arms.coin ins s at_ law operands payload τ
  | .own (.coin law) (_ :: _) at_ _ _ τ, s => do
      let codes ← codesAt arms (T.key ins s.view at_.site) (dec.reach at_.site)
      match (dec.reader at_ law τ).runOn codes with
      | some value =>
          pure (some (value, { s with view := s.view ++
            [.coin at_.site τ value ((dec.reader at_ law τ).reads codes)] }))
      | none => pure none
  | .own (.request _) .., _ => pure none
  | .hear .., _ => pure none
  | .begin _, s => pure (some ((0 : ℕ), s))
  | .settle _, s => pure (some ((), s))

/-- The monad of the game's handler: a feed as state, a failure, the game's oracles. -/
abbrev GameM (spec : OracleSpec ι) (M : Model V) (Code : Type) : Type → Type :=
  StateT (Feed M Code) (OptionT (OracleComp spec))

/-- **The game's handler**: `step` as a handler of the verifier's effects. -/
noncomputable def answer (arms : Arms T spec) (ins : Ins) :
    QueryImpl (specOf (RSig M)) (GameM spec M Code) :=
  ⟨fun op s => OptionT.mk (step arms ins op s)⟩

variable {Out : Type}

/-- **A process run in the game** from a feed: the simulation of the embedded process by the
handler. -/
noncomputable def runFrom (arms : Arms T spec) (ins : Ins) {A : Type} (p : Program M A)
    (s : Feed M Code) : OracleComp spec (Option ((A ⊕ Stop) × Feed M Code)) :=
  ((simulateQ (answer arms ins) (embed p)).run s).run

/-- **The verifier's run in the game**: from the given messages and an empty view. -/
noncomputable def runVerifier (arms : Arms T spec) (verifier : Ins → Program M Out) (ins : Ins)
    (messages : List ((τ : V.Ty) × M.Val τ)) : OracleComp spec (Option (Out ⊕ Stop)) :=
  (fun r => r.map (·.1)) <$> runFrom arms ins (verifier ins) ⟨messages, [], 0⟩

variable (M) in
/-- What an adversary gives: a statement and the prover's messages. -/
abbrev Claim (Ins : Type) : Type := Ins × List ((τ : V.Ty) × M.Val τ)

/-- **A game over arms**: the adversary, then the verifier on what it gave. -/
noncomputable def gameOver (arms : Arms T spec) (verifier : Ins → Program M Out)
    (adversary : OracleComp spec (Claim M Ins)) : OracleComp spec (Ins × Option (Out ⊕ Stop)) := do
  let claim ← adversary
  let ending ← runVerifier arms verifier claim.1 claim.2
  pure (claim.1, ending)

variable (T) in
/-- **The arms of the statement's game**: a cell is the table's, and a coin that nobody hears
is drawn fresh by its law, on the uniform side of the oracle. -/
noncomputable def plainArms (draws : LawDraws M) : Arms T T.spec where
  cell key := liftM (T.spec.query (.inr key))
  coin _ _ _ law operands payload τ :=
    match draws law operands payload τ with
    | some draw => some <$> liftComp draw T.spec
    | none => pure none

variable (T) in
/-- **The game**: the adversary, then the verifier on what it gave, a private coin fresh. -/
noncomputable def game (draws : LawDraws M) (verifier : Ins → Program M Out)
    (adversary : OracleComp T.spec (Claim M Ins)) :
    OracleComp T.spec (Ins × Option (Out ⊕ Stop)) :=
  gameOver (plainArms T draws) verifier adversary

/-- **The event**: the statement is valid, the relation rejects it, and the verifier returns an
output that is not lost. -/
def Wins (valid rejected : Ins → Prop) (lost : Ins → Out → Prop)
    (out : Ins × Option (Out ⊕ Stop)) : Prop :=
  valid out.1 ∧ rejected out.1 ∧ ∃ a, out.2 = some (.inl a) ∧ ¬ lost out.1 a

variable (T) in
/-- **Soundness in the random oracle model**: for every adversary of at most `Q` table queries,
the event has probability at most `ε Q`. -/
def Sound (draws : LawDraws M) (verifier : Ins → Program M Out)
    (valid rejected : Ins → Prop) (lost : Ins → Out → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (Q : ℕ) (adversary : OracleComp T.spec (Claim M Ins)),
    IsQueryBoundP adversary (·.isRight) Q →
      Pr{let z ← randomOracleLoggedRun (game T draws verifier adversary)}[
        Wins valid rejected lost z.1.1] ≤ ε Q

end Process

section Judgment
variable {V : Vocabulary} {M : Model V}

/-- A coin that the role owns. -/
def isCoin : ROp M → Bool
  | .own (.coin _) _ _ _ _ _ => true
  | _ => false

/-- A coin that the role owns and that nobody hears. -/
def isUnheard : ROp M → Bool
  | .own (.coin _) [] _ _ _ _ => true
  | _ => false

/-- A coin that the role owns and that someone hears. -/
def isHeard : ROp M → Bool
  | .own (.coin _) (_ :: _) _ _ _ _ => true
  | _ => false

/-- The replies that a judgment speaks of at an effect that is no coin: a message that is got
is valid; a beginning is `0`; at a request and at what the role hears, which the game of the
statement does not answer, what a world may give (`Permitted`); any reply of another effect.
A judgment by fees speaks of exactly the permitted replies, so it is a judgment in this sense
(`roundByRound_of_fees`). -/
def Replied : (op : ROp M) → (RSig M).Reply op → Prop
  | .get _ _ _ τ, value => M.Valid τ value
  | .begin _, n => n = 0
  | .own (.request service) hearers at_ operands payload τ, value =>
      Permitted M (.own (.request service) hearers at_ operands payload τ) value
  | .hear _ _ _ τ, value => M.Valid τ value
  | _, _ => True

variable (M) {Ins Out : Type}

/-- **Round-by-round soundness of a family of processes**: a predicate *doomed* of a statement
and of what is left of the run. A rejected statement starts doomed; a step that is not a coin
keeps doom at every reply that the game can give; at a doomed coin a sampler of its law
**exists** and the coin leaves doom under it with probability at most its error (one error for
a coin that someone hears and one for a coin that nobody hears, by occurrence); an output at
doom is lost. -/
structure RoundByRound (verifier : Ins → Program M Out) (draws : LawDraws M)
    (rejected : Ins → Prop) (lost : Ins → Out → Prop) (heard unheard : Occurrence → ℝ≥0∞) where
  doomed : Ins → Program M Out → Prop
  start : ∀ ins, rejected ins → doomed ins (verifier ins)
  kept : ∀ ins op k, doomed ins (.call op k) → isCoin op = false →
    ∀ reply, Replied op reply → doomed ins (k reply)
  coin : ∀ ins law hearers at_ operands payload τ k,
    doomed ins (.call (.own (.coin law) hearers at_ operands payload τ) k) →
    ∃ draw, draws law operands payload τ = some draw ∧
      Pr{let value ← draw}[¬ doomed ins (k value)] ≤
        (if hearers = [] then unheard at_ else heard at_)
  ended : ∀ ins out, doomed ins (.done out) → lost ins out

variable {M}

/-- **The private coins' errors along a path are within a number.** A coin that nobody hears
adds its error; `other` is any other effect. -/
inductive UnheardWithin (unheard : Occurrence → ℝ≥0∞) {A : Type} : ℝ≥0∞ → Program M A → Prop
  | done (a : A) : UnheardWithin unheard 0 (.done a)
  | halt (why : Stop) : UnheardWithin unheard 0 (.halt why)
  | unheard {c : ℝ≥0∞} (law : V.LawKey) (at_ : Occurrence) (operands : List V.Ty)
      (payload : HList M.Val operands) (τ : V.Ty) (k : M.Val τ → Program M A)
      (rest : ∀ value, UnheardWithin unheard c (k value)) :
      UnheardWithin unheard (unheard at_ + c) (.call (.own (.coin law) [] at_ operands payload τ) k)
  | other {c : ℝ≥0∞} (op : ROp M) (not : isUnheard op = false)
      (k : (RSig M).Reply op → Program M A)
      (rest : ∀ reply, UnheardWithin unheard c (k reply)) : UnheardWithin unheard c (.call op k)
  | more {c c' : ℝ≥0∞} {p : Program M A} (le : c ≤ c') (within : UnheardWithin unheard c p) :
      UnheardWithin unheard c' p

/-- **The effects that a predicate counts are at most `n` along every path.** -/
inductive CountedAtMost (counts : ROp M → Bool) {A : Type} : ℕ → Program M A → Prop
  | done (n : ℕ) (a : A) : CountedAtMost counts n (.done a)
  | halt (n : ℕ) (why : Stop) : CountedAtMost counts n (.halt why)
  | counted (n : ℕ) (op : ROp M) (is : counts op = true) (k : (RSig M).Reply op → Program M A)
      (rest : ∀ reply, CountedAtMost counts n (k reply)) : CountedAtMost counts (n + 1) (.call op k)
  | other (n : ℕ) (op : ROp M) (not : counts op = false) (k : (RSig M).Reply op → Program M A)
      (rest : ∀ reply, CountedAtMost counts n (k reply)) : CountedAtMost counts n (.call op k)
  | more {n n' : ℕ} {p : Program M A} (le : n ≤ n') (within : CountedAtMost counts n p) :
      CountedAtMost counts n' p

/-- **The heard coins along a path are at most `n`.** A coin of reach 0 asks nothing of the
table and is counted: it can leave doom. -/
abbrev HeardAtMost {A : Type} (n : ℕ) (p : Program M A) : Prop := CountedAtMost isHeard n p

/-- An effect that a process asks at some replies. -/
inductive Asks {A : Type} (op : ROp M) : Program M A → Prop
  | here (k : (RSig M).Reply op → Program M A) : Asks op (.call op k)
  | later (op' : ROp M) (k : (RSig M).Reply op' → Program M A) (reply : (RSig M).Reply op')
      (rest : Asks op (k reply)) : Asks op (.call op' k)

variable {Code : Type} [Fintype Code] [Nonempty Code]

/-- **The ratio of each heard coin**: at every heard coin that a process of the family asks, the
law has a sampler, and the coin's reader on fresh uniform codes gives each value with at most
`1 + δ` times the law's probability of it. -/
def HeardRatio [SampleableType Code] (dec : Decoding M Code) (draws : LawDraws M)
    (δ : Occurrence → ℝ≥0∞) (verifier : Ins → Program M Out) : Prop :=
  ∀ ins law hearers at_ operands payload τ, hearers ≠ [] →
    Asks (.own (.coin law) hearers at_ operands payload τ) (verifier ins) →
    ∃ draw, draws law operands payload τ = some draw ∧
      ∀ value, Pr{let out ← (dec.reader at_ law τ).sample}[out = some value] ≤
        (1 + δ at_) * Pr{let drawn ← draw}[drawn = value]

/-- **Each law that the model draws is a uniform code read by a function.** -/
def UniformLaws (draws : LawDraws M) : Prop :=
  ∀ (law : V.LawKey) (operands : List V.Ty) (payload : HList M.Val operands) (τ : V.Ty)
    (draw : ProbComp (M.Val τ)), draws law operands payload τ = some draw →
      ∃ (C : Type) (_ : SampleableType C) (read : C → M.Val τ), draw = read <$> ($ᵗ C)

variable (M)

/-- **The transfer**, for a family of processes: from the judgment, the ratios, a number above
each heard coin's error times its ratio, a bound `k` on the heard coins along every path, a
number above the private coins' errors along every path, and uniform laws, the event has
probability at most `(Q + k) · error + unheardError` for every adversary of at most `Q` table
queries. -/
def TransferByCoins (verifier : Ins → Program M Out) : Prop :=
  ∀ (Code : Type) [Fintype Code] [Nonempty Code] (dec : Decoding M Code)
    (T : KeyedTable M Ins dec) (draws : LawDraws M)
    (valid rejected : Ins → Prop) (lost : Ins → Out → Prop)
    (heard unheard δ : Occurrence → ℝ≥0∞) (error unheardError : ℝ≥0∞) (k : ℕ),
    T.Determines →
    RoundByRound M verifier draws rejected lost heard unheard →
    (letI := SampleableType.ofFintype Code; HeardRatio dec draws δ verifier) →
    (∀ at_, heard at_ * (1 + δ at_) ≤ error) →
    (∀ ins, HeardAtMost k (verifier ins)) →
    (∀ ins, UnheardWithin unheard unheardError (verifier ins)) →
    UniformLaws draws →
    Sound T draws verifier valid rejected lost fun Q => (Q + k : ℕ) * error + unheardError

end Judgment

end ZkcFormal.Transfer
