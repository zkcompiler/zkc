module

public import Demonstrandum.Source.Follows.Ideal
public import Demonstrandum.Source.Decision.Tree
public import Demonstrandum.Source.Tally.Bounds
public import Demonstrandum.Theory.Opening.Transfer
public import Demonstrandum.Bridge.Opening.Budget

/-!
# From the public description of an export to openings at queries

The ideal interaction at the names of an export's description is taken at payloads with no salt
(`Unsalted`). Where every output that it accepts at an end that a path reaches has a witness of
the output relation (`Closes`), the author's export of it gives a round-by-round record of its
acceptance at the claims that have a witness, with the author's error (`acceptance`), and so a
route from its ideal game with no target (`authorRoute`). **The route of a deployment of the
description** (`deployDescription`) joins the provider's transfer of the game over wire messages,
that route and a certificate of the provider's game.

What a tally of the description says holds of the hearing at names (`names_tells`). A decision
whose cost at a price that charges the tariff is within a count and a work makes the interaction
at names bounded at them (`bounded_of_cost`).

A path of a hearing is carried through a reader of wire messages to a path of as many wire
messages, with the same end (`throughPath`). A positioned run that reaches an end hears at most
the bound of its hearing at names (`positionedLength`), and a list of heard values with no more
values than handles is of oracle messages alone (`filled`).
-/

@[expose] public section

namespace Demonstrandum.Source

open Quod.Datum Demonstrandum.Opening OracleSpec OracleComp

/-! ## From the public description to openings at queries -/

/-- The salt at every label: none. -/
abbrev Unsalted (_ : OracleLabel) := Unit

variable {v : Vocabulary} {I : Interpretation v} {Plain : Type}
  {Payload Com Evidence : OracleLabel → Type} {Witness Given : Type}
  {relationIn : Val I.carrier → Witness → Prop} {relationOut : Val I.carrier → Given → Prop}
  {description : Exported v}
  {hears : Reader I (Heard Plain OracleLabel (Name OracleLabel))}
  {sizes : List Nat} [∀ t, SampleableType (CoinOf I t)]

/-- **Acceptance closes the output relation**: at an end that a path reaches, an output that the
interaction accepts has a witness of the output relation. The witness may depend on the claim,
the path and the transcript. -/
def Closes {Message CoinType : Type} {Coin : CoinType → Type} [DecidableEq CoinType]
    {Claim Transcript Output Result : Type}
    (protocol : Interaction Message CoinType Coin Claim Transcript Output)
    (relation : Output → Result → Prop) : Prop :=
  ∀ claim path transcript output,
    (protocol.hearing claim).advance path = some (.done transcript) →
    protocol.accepts claim transcript output → ∃ result, relation output result

/-- **The record of the ideal acceptance**: from the author's export of the ideal interaction at
names with no salt, where acceptance closes the output relation, a round-by-round record of the
interaction that says only whether it accepts, at the claims that have a witness, with the error
of the author's export. -/
def acceptance
    {read : (l : OracleLabel) → Payload l → QueryPosition I l → AnswerOf I l}
    (author : Export ((description.names I hears sizes).ideal Unsalted read) relationIn relationOut)
    (closed : Closes ((description.names I hears sizes).ideal Unsalted read) relationOut) :
    RoundByRound ((description.names I hears sizes).acceptance.ideal Unsalted read)
      (fun claim (_ : Unit) => ∃ witness, relationIn claim witness) (fun _ (_ : Unit) => True)
      (Backward.unit _ _ _ _) author.error := by
  refine RoundByRound.idealAcceptance ?_
  refine author.record.acceptedWhere.ofInside (Interaction.inside_of_fewer
    (interaction := ((description.names I hears sizes).ideal Unsalted read).acceptedWhere
      fun output => ∃ given, relationOut output given) (fun _ => rfl) ?_)
  rintro claim path transcript _ reached ⟨output, accepted⟩
  exact ⟨output, accepted, closed claim path transcript output reached accepted⟩

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  [DecidableEq Plain] [DecidableEq (Val I.carrier)]
  [∀ l, DecidableEq (Com l)] [∀ l, DecidableEq (Payload l)]
  (provider : Rules prim Com Payload (QueryPosition I) (AnswerOf I) Evidence)
  (drawing : Drawing (CoinTypeOf v) (CoinOf I))
  (author : Export ((description.names I hears sizes).ideal Unsalted provider.read)
    relationIn relationOut)
  (closed : Closes ((description.names I hears sizes).ideal Unsalted provider.read) relationOut)
  (blocks : Nat)
  (atMost : ∀ claim, (((description.names I hears sizes).ideal Com provider.read).hearing
    claim).blocksAtMost blocks)
  (largest : ENNReal) (below : ∀ claim path, author.error claim path ≤ largest)

/-- **The author's route**: the record of `acceptance` as a route from the ideal game at the
commitments, at the claims that have a witness, with no target (`RoundByRound.idealRoute`), at
hearings of at most `blocks` blocks and an error of each at most `largest`. -/
noncomputable def authorRoute :
    Route ((description.names I hears sizes).idealGame Com provider.read drawing
      (fun claim => ∃ witness, relationIn claim witness)) [] :=
  (acceptance author closed).idealRoute Com drawing blocks atMost largest below

/-- **The route of a deployment of the description**: from the game over wire messages of the
provider's rules to the problems of a certificate of the provider's game (`deploy`), by the
provider's transfer at a positional reading of the wire as the compiled hearing and the author's
route (`authorRoute`). -/
noncomputable def deployDescription
    (format : Format Plain (AnswerOf I) Evidence)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (extract : ∀ l, Com l → QueryLog prim → Payload l)
    (tariff : OracleLabel → Nat) (messages count work : Nat)
    {Wire Bytes : Type} [DecidableEq Wire] [DecidableEq Bytes]
    (wire : Val I.carrier → Hearing Wire (CoinTypeOf v) (CoinOf I)
      (Opening.Transcript Com (QueryPosition I) (AnswerOf I) Evidence
        (Val I.carrier) (Val I.carrier)))
    (line : Line (Val I.carrier) Wire Bytes)
    (reading : PositionalReading wire (provider.compile format
      (description.names I hears sizes)).hearing)
    (extracts : ∀ l, provider.holding l = .extracts (extract l))
    (heard : ∀ claim, ((description.names I hears sizes).hearing claim).heardAtMost messages)
    (bounded : Bounded (description.names I hears sizes) tariff count work)
    (certificate : Certificate (provider.game tariff count work world start classes)) :
    Route (provider.overWire drawing world start classes
      (fun claim => ∃ witness, relationIn claim witness) wire line) certificate.problems :=
  deploy
    (provider.transfer format (description.names I hears sizes) drawing world start classes
      (fun claim => ∃ witness, relationIn claim witness) extract tariff messages count work
      wire line reading extracts heard bounded)
    (authorRoute provider drawing author closed blocks atMost largest below)
    certificate

/-! ## What a run hears -/

section Tells

/-- **What a tally says holds of the hearing at names**: where a property is kept by the tally's
rules, the description is checked, the tally of the description at the sizes goes from `first` to
`last`, and the property at `last` holds of a rejection and of every value, it holds at `first`
of the hearing of the interaction at names at any claim. -/
theorem names_tells {v : Vocabulary} {I : Interpretation v} {Plain S : Type}
    {read : Reader I (Heard Plain OracleLabel (Name OracleLabel))}
    {t : Tally S} {P : S → Hearing (Heard Plain OracleLabel (Name OracleLabel))
      (CoinTypeOf v) (CoinOf I) (Val I.carrier) → Prop}
    (tells : Tells t read P) (root : Exported v) (checked : root.description.checked v = true)
    (sizes : List Nat) (claim : Val I.carrier) (first last : S)
    (folded : root.description.tally t sizes first = some last) (good : P last .reject)
    (ends : ∀ value, P last (.done value)) :
    P first ((root.names I read sizes).hearing claim) := by
  have held := ResolvedDescription.tells tells root.description checked sizes
    (List.range root.description.source.signature.roles.length)
    (claim :: root.description.source.signature.verifiers.map fun _ => .tuple [])
    first last folded good pure (fun x => ends x)
  rwa [bind_pure] at held

end Tells

/-! ## The cost of the decision -/

section Cost

variable {v : Vocabulary} {I : Interpretation v}

/-- **A decision within its cost is bounded**: where the description's program that decides is
`decision`, the price charges the tariff, and the cost of `decision` at the sizes is at most
`count` in `occurrences` and at most `total` in `work`, the interaction at names at those sizes
is bounded at the tariff, `count` and `total`. -/
theorem bounded_of_cost {Plain : Type}
    (read : Reader I (Heard Plain OracleLabel (Name OracleLabel)))
    (root : Exported v) (sizes : List Nat) {decision : Resolved}
    (projected : root.description.program? v .decide = some decision)
    {tariff : OracleLabel → Nat} {price : Performing} {occurrences work : Counted}
    (charges : Charges I tariff price occurrences work)
    {count total : Nat} (reads : costIn decision price sizes occurrences ≤ count)
    (checks : costIn decision price sizes work ≤ total) :
    Bounded (root.names I read sizes) tariff count total := by
  intro claim packet
  change PFunctor.FreeM.IsChargeBound (decidingOf I (linkedDecision I root.description sizes claim
    (wireOf packet))).run (Opening.charge tariff) (count, total)
  rw [← decision_code projected]
  exact (fits_of_within charges (within_meaning decision price sizes _)).mono
    (Prod.mk_le_mk.2 ⟨reads, checks⟩)

end Cost

/-! ## Reading a complete commitment prefix and an opening suffix -/

section Paths

variable {CoinType : Type} {Coin : CoinType → Type} [DecidableEq CoinType]
  {Wire Message View : Type}

/-- **A path carried through a reader of wire messages**: where a hearing reaches `last` along a
path, and at every place within the path's messages after `before` each message of the path is
what the reader reads of some chunk, there is a path of as many wire messages along which the
hearing through the reader after `before` reaches the hearing through the reader of `last` after
those messages. -/
theorem throughPath (read : List Wire → Wire → Option Message)
    {h last : Hearing Message CoinType Coin View} {path : Path Message CoinType Coin}
    (reached : h.advance path = some last) (before : List Wire)
    (writes : ∀ place : List Wire, before.length ≤ place.length →
      place.length < before.length + (Path.messages path).length →
      ∀ m ∈ Path.messages path, ∃ chunk, read place chunk = some m) :
    ∃ sent : Path Wire CoinType Coin,
      (Path.messages sent).length = (Path.messages path).length ∧
      (Hearing.through read before h).advance sent =
        some (Hearing.through read (before ++ Path.messages sent) last) := by
  induction path generalizing h before with
  | nil =>
    simp only [Hearing.advance, Option.some.injEq] at reached
    subst last
    exact ⟨[], rfl, by simp [Hearing.advance, Path.messages]⟩
  | cons step path ih =>
    cases h <;> cases step <;> simp only [Hearing.advance, reduceCtorEq] at reached
    · rename_i next m
      simp only [Path.messages, List.length_cons] at writes
      obtain ⟨chunk, found⟩ := writes before le_rfl (by omega) m List.mem_cons_self
      obtain ⟨sent, count, lifted⟩ := ih reached (before ++ [chunk]) (by
        intro place low high x member
        simp only [List.length_append, List.length_singleton] at low high
        exact writes place (by omega) (by omega) x (List.mem_cons_of_mem _ member))
      refine ⟨.heard chunk :: sent, by simp [Path.messages, count], ?_⟩
      simp only [Hearing.through, Hearing.advance, found, Option.elim_some, Path.messages]
      rw [lifted, List.append_assoc, List.singleton_append]
    · split at reached
      · rename_i same
        subst same
        rename_i type value next
        obtain ⟨sent, count, lifted⟩ := ih reached before writes
        refine ⟨.coin type value :: sent, count, ?_⟩
        simp only [Hearing.through, Hearing.advance, ↓reduceDIte, Path.messages]
        exact lifted
      · contradiction

section Counts

variable {Plain Label : Type} {Handle : Label → Type}

/-- **A positioned run hears at most the bound at names**: where a hearing at names hears at most
`n` values, a path along which the hearing positioned at a table reaches an end has at most `n`
messages. -/
theorem positionedLength {n : Nat}
    {h : Hearing (Heard Plain Label (Name Label)) CoinType Coin View}
    {table : Handles Label Handle} {path : Path (Heard Plain Label Handle) CoinType Coin}
    {tr : View × Handles Label Handle}
    (heard : h.heardAtMost n) (reached : (h.positioned table).advance path = some (.done tr)) :
    (Path.messages path).length ≤ n := by
  induction path generalizing h table n with
  | nil => exact Nat.zero_le _
  | cons step path ih =>
    cases h <;> cases step <;>
      simp only [Hearing.positioned, Hearing.advance, reduceCtorEq] at reached
    · cases n with
      | zero => exact heard.elim
      | succ n => exact Nat.succ_le_succ (ih (heard _) reached)
    · split at reached
      · exact ih (heard _) reached
      · contradiction

/-- **Heard values with as many handles are oracle messages**: where a list of heard values has at
most as many values as the handles among it, and every handle is at `label`, every value is an
oracle message at `label`. -/
theorem filled {messages : List (Heard Plain Label Handle)} {label : Label}
    (full : messages.length ≤ (Heard.handles messages).length)
    (only : ∀ a ∈ Heard.handles messages, a.1 = label) :
    ∀ m ∈ messages, ∃ d, m = .oracle label d := by
  induction messages with
  | nil => simp
  | cons m rest ih =>
    cases m with
    | plain =>
      exact absurd (Nat.le_trans full (Heard.length_handles rest)) (Nat.not_succ_le_self _)
    | oracle other d =>
      obtain rfl := (show other = label from only ⟨other, d⟩ List.mem_cons_self)
      intro x member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨d, rfl⟩
      · exact ih (Nat.le_of_succ_le_succ full)
          (fun a ha => only a (List.mem_cons_of_mem _ ha)) x later

end Counts

end Paths

end Demonstrandum.Source

end
