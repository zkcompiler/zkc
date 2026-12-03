module

public import Zkc.Core.Scheme.Line
public import Zkc.Core.Scheme.Draws
public import Zkc.Core.Program.OccurrenceLemmas

@[expose] public section

/-!
The line that tells a public coin, as a pair of channels.

A scheme with a proof has no coin of the verifier that the prover hears as an event: the line
obtains the coin by draws of its own and tells it to the lines below. Each of the two roles
gives the value to nobody, at the coin's occurrence under the role's key of the line. A line
below may write a told coin into the proof or compare it with one read from the proof; one
that does neither sends it on. So one telling line serves every layout.

The line is one schedule over a source of units (`Telling`). A message of the prover that the
verifier gets is made units, its label and then its value, and the state takes them, where the
scheme absorbs its slot. A coin has a plan (`Draw`): the state takes the units of the coin's
label, and the value is drawn from the source by the plan, each decoder up to its bound; a
decoder that gives nothing at its bound stops the line `exhausted`, at the coin's occurrence
under the line's own key.

The source is one of two (`Telling.Source`), and the worlds differ in it and in the state
alone. Squeezed: the units of a draw are a function of the state, with the state after; this
is the transcript of a derived construction. Asked: they are the answer of a service of the
world to a question that the state gives, the verifier's request, which the prover hears; this
is the ideal transcript. Each draw of a coin is asked at an occurrence of its own, the coin's
under a frame of the draw's number and the line's own key (`Telling.drawAt`). The verifier
asks and the prover hears: two requests of one protocol would be two effects with two answers,
and no process of the protocol continues with both.

A value that the line adds is told apart from every event of the program by its occurrence: no
occurrence of a typed program's meaning is under the frame of a line
(`protocolMeaning_occsOfProgram`, `Occurrence.under_ne_ofProgram`).

What the line shows of one event, for an automaton over the protocol's events
(`Telling.onProtocol_flow`, `Telling.onProtocol_told`, `Telling.onProtocol_given`): a flow as
itself, a coin of the verifier that the prover hears as the two tells, every other value that
the world gives as itself. A fact about every run under the line is lifted from these.

From a start, a telling line is a line of a scheme (`Telling.line`), each role's side made by
the role (`Telling.proverLine`, `Telling.verifierLine`): the whole state is each role's view.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- Where a telling line gets the units of a draw of a count, on a state `σ`: squeezed from
the state, with the state after, or the stop; or asked of a service of the world, with the
question that the state gives for the count and the state after the question. -/
inductive Telling.Source (σ : Type) (unitTy : V.Ty) where
  | squeezed (squeeze : σ → Nat → Except Stop (List (M.Val unitTy) × σ))
  | asked (service : Key) (ins : List V.Ty) (question : σ → Nat → HList M.Val ins × σ)

/-- What a telling line does, at a model, on a state `σ`, over the functions of a program: the
type of its units; which messages it absorbs, by the slot, the kind and the type; the units of
a message at an occurrence, its label and then its value; how the state takes units; the units
of the label of a coin at an occurrence; the plan of a coin's draw, by the slot, the law and
the type; and its source. A computation that fails gives the stop. -/
structure Telling (fns : List (FnHeader V)) (σ : Type) where
  unitTy : V.Ty
  fnTable : FnTable M fns
  absorbs : Slot → FlowKind → V.Ty → Bool
  units : Occurrence → (τ : V.Ty) → M.Val τ → Except Stop (List (M.Val unitTy))
  take : σ → List (M.Val unitTy) → Except Stop σ
  label : Occurrence → Except Stop (List (M.Val unitTy))
  plan : Slot → V.LawKey → (τ : V.Ty) → Option (Draw V fns unitTy τ)
  source : Telling.Source M σ unitTy

variable {M} {fns : List (FnHeader V)} {σ : Type}

/-- The state after a message: its units, taken. -/
def Telling.absorb (t : Telling M fns σ) (s : σ) (at_ : Occurrence) (τ : V.Ty) (x : M.Val τ) :
    Except Stop σ := do
  let units ← t.units at_ τ x
  t.take s units

/-- The plan of a coin and the state after its label, or the stop: `undefined` for a coin with
no plan. -/
def Telling.begin (t : Telling M fns σ) (s : σ) (at_ : Occurrence) (law : V.LawKey) (τ : V.Ty) :
    Except Stop (Draw V fns t.unitTy τ × σ) :=
  match t.plan at_.slot law τ with
  | none => .error .undefined
  | some draw => do
      let label ← t.label at_
      let next ← t.take s label
      .ok (draw, next)

/-- The state after a message, or the stop of its absorption, as the rest of a clause. -/
def Telling.absorbed {S : Sig} {H A : Type} (t : Telling M fns σ) (blame : Stop → H)
    (s : σ) (at_ : Occurrence) (τ : V.Ty) (x : M.Val τ) (a : A) : Process S H (A × σ) :=
  match t.absorb s at_ τ x with
  | .ok next => .done (a, next)
  | .error why => .halt (blame why)

/-- **The occurrence of a draw of a coin**: the coin's, under a frame of the draw's number and
then the line's own key. -/
def Telling.drawAt (own : Key) (at_ : Occurrence) (number : Nat) : Occurrence :=
  (at_.under (.iteration own number)).under (.line own)

/-- The stop of a coin whose draws ran out: `exhausted` at the coin's occurrence under the
line's own key. -/
def Telling.exhaustedAt (own : Key) (at_ : Occurrence) : Stop :=
  .declared .exhausted (at_.under (.line own))

/-- **The source on the protocol**, for the draws of a coin, on the state with the number of
the next draw: the units squeezed, or the verifier's request, which the coin's hearers hear. A
squeeze that fails names both roles: each computes it. -/
def Telling.Source.onProtocol {unitTy : V.Ty} (source : Telling.Source M σ unitTy)
    (prover verifier : Role) (own : Key) (hearers : List Role) (at_ : Occurrence)
    (s : σ × Nat) (count : Nat) :
    Process (GSig M) (List Role × Stop) (List (M.Val unitTy) × (σ × Nat)) :=
  match source with
  | .squeezed squeeze =>
      match squeeze s.1 count with
      | .ok out => .done (out.1, (out.2, s.2 + 1))
      | .error why => .halt ([prover, verifier], why)
  | .asked service ins question =>
      .call (.given (.request service) verifier hearers (Telling.drawAt own at_ s.2) ins
        (question s.1 count).1 (.seq unitTy (some count))) fun units =>
      .done (units, ((question s.1 count).2, s.2 + 1))

/-- **The prover's part of the source**: the units squeezed, or the hearing of the request. -/
def Telling.Source.onProver {unitTy : V.Ty} (source : Telling.Source M σ unitTy)
    (verifier : Role) (own : Key) (at_ : Occurrence) (s : σ × Nat) (count : Nat) :
    Process (RSig M) Stop (List (M.Val unitTy) × (σ × Nat)) :=
  match source with
  | .squeezed squeeze =>
      match squeeze s.1 count with
      | .ok out => .done (out.1, (out.2, s.2 + 1))
      | .error why => .halt why
  | .asked service _ question =>
      .call (.hear (.request service) verifier (Telling.drawAt own at_ s.2)
        (.seq unitTy (some count))) fun units =>
      .done (units, ((question s.1 count).2, s.2 + 1))

/-- **The verifier's part of the source**: the units squeezed, or its request. -/
def Telling.Source.onVerifier {unitTy : V.Ty} (source : Telling.Source M σ unitTy)
    (own : Key) (hearers : List Role) (at_ : Occurrence) (s : σ × Nat) (count : Nat) :
    Process (RSig M) Stop (List (M.Val unitTy) × (σ × Nat)) :=
  match source with
  | .squeezed squeeze =>
      match squeeze s.1 count with
      | .ok out => .done (out.1, (out.2, s.2 + 1))
      | .error why => .halt why
  | .asked service ins question =>
      .call (.own (.request service) hearers (Telling.drawAt own at_ s.2) ins
        (question s.1 count).1 (.seq unitTy (some count))) fun units =>
      .done (units, ((question s.1 count).2, s.2 + 1))

/-- **A coin on the protocol**, of the verifier, that the prover hears: the state takes the
coin's label, the value is drawn by the coin's plan from the source, and each of the two roles
tells it to nobody under its key of the line. A stop of what the line computes names both
roles: each computes it. -/
def Telling.coinOnProtocol (t : Telling M fns σ) (prover verifier : Role)
    (tellP tellV own : Key) (s : σ) (law : V.LawKey) (hearers : List Role) (at_ : Occurrence)
    (τ : V.Ty) : Process (GSig M) (List Role × Stop) (M.Val τ × σ) :=
  match t.begin s at_ law τ with
  | .error why => .halt ([prover, verifier], why)
  | .ok begun =>
      (begun.1.run M t.fnTable (t.source.onProtocol prover verifier own hearers at_)
        (fun why => ([prover, verifier], why))
        ([prover, verifier], Telling.exhaustedAt own at_) (begun.2, 0)).bind fun out =>
      .call (.flow .message prover [] (at_.under (.line tellP)) τ out.1) fun _ =>
      .call (.flow .message verifier [] (at_.under (.line tellV)) τ out.1) fun _ =>
      .done (out.1, out.2.1)

/-- **The prover's part of a coin**: the same draws from the prover's part of the source, then
told under the prover's key. -/
def Telling.coinOnProver (t : Telling M fns σ) (verifier : Role) (tell own : Key) (s : σ)
    (law : V.LawKey) (at_ : Occurrence) (τ : V.Ty) : Process (RSig M) Stop (M.Val τ × σ) :=
  match t.begin s at_ law τ with
  | .error why => .halt why
  | .ok begun =>
      (begun.1.run M t.fnTable (t.source.onProver verifier own at_) id
        (Telling.exhaustedAt own at_) (begun.2, 0)).bind fun out =>
      .call (.give .message [] (at_.under (.line tell)) τ out.1) fun _ =>
      .done (out.1, out.2.1)

/-- **The verifier's part of a coin**: the same draws from the verifier's part of the source,
then told under the verifier's key. -/
def Telling.coinOnVerifier (t : Telling M fns σ) (tell own : Key) (s : σ) (law : V.LawKey)
    (hearers : List Role) (at_ : Occurrence) (τ : V.Ty) :
    Process (RSig M) Stop (M.Val τ × σ) :=
  match t.begin s at_ law τ with
  | .error why => .halt why
  | .ok begun =>
      (begun.1.run M t.fnTable (t.source.onVerifier own hearers at_) id
        (Telling.exhaustedAt own at_) (begun.2, 0)).bind fun out =>
      .call (.give .message [] (at_.under (.line tell)) τ out.1) fun _ =>
      .done (out.1, out.2.1)

/-- **The telling line on the protocol.** A message from the prover that the verifier gets is
given and then absorbed where the line absorbs it. A coin of the verifier that the prover
hears is drawn and told by each of the two roles. A stop of an absorption names both roles:
each computes it. -/
def Telling.onProtocol (t : Telling M fns σ) (prover verifier : Role) (tellP tellV own : Key) :
    Channel (GSig M) (GSig M) (List Role × Stop) σ where
  clause
    | .flow kind giver getters at_ τ x, s =>
        .call (.flow kind giver getters at_ τ x) fun u =>
          if giver = prover ∧ verifier ∈ getters ∧ t.absorbs at_.slot kind τ = true then
            t.absorbed (fun why => ([prover, verifier], why)) s at_ τ x u
          else .done (u, s)
    | .given (.coin law) owner hearers at_ ins payload τ, s =>
        if owner = verifier ∧ prover ∈ hearers then
          t.coinOnProtocol prover verifier tellP tellV own s law hearers at_ τ
        else .call (.given (.coin law) owner hearers at_ ins payload τ) fun v => .done (v, s)
    | .given (.request service) owner hearers at_ ins payload τ, s =>
        .call (.given (.request service) owner hearers at_ ins payload τ) fun v => .done (v, s)

/-- **The telling line on the prover**: its own message to the verifier is given and absorbed;
a coin of the verifier that it hears is the prover's part of the coin. -/
def Telling.onProver (t : Telling M fns σ) (verifier : Role) (tell own : Key) :
    Channel (RSig M) (RSig M) Stop σ where
  clause
    | .give kind getters at_ τ x, s =>
        .call (.give kind getters at_ τ x) fun u =>
          if verifier ∈ getters ∧ t.absorbs at_.slot kind τ = true then
            t.absorbed id s at_ τ x u
          else .done (u, s)
    | .hear (.coin law) owner at_ τ, s =>
        if owner = verifier then t.coinOnProver verifier tell own s law at_ τ
        else .call (.hear (.coin law) owner at_ τ) fun v => .done (v, s)
    | .hear (.request service) owner at_ τ, s =>
        .call (.hear (.request service) owner at_ τ) fun v => .done (v, s)
    | .get kind giver at_ τ, s => .call (.get kind giver at_ τ) fun x => .done (x, s)
    | .own kind hearers at_ ins payload τ, s =>
        .call (.own kind hearers at_ ins payload τ) fun v => .done (v, s)
    | .begin at_, s => .call (.begin at_) fun n => .done (n, s)
    | .settle at_, s => .call (.settle at_) fun u => .done (u, s)

/-- **The telling line on the verifier**: a message that it gets from the prover is absorbed;
its own coin that the prover hears is the verifier's part of the coin. -/
def Telling.onVerifier (t : Telling M fns σ) (prover : Role) (tell own : Key) :
    Channel (RSig M) (RSig M) Stop σ where
  clause
    | .get kind giver at_ τ, s =>
        .call (.get kind giver at_ τ) fun x =>
          if giver = prover ∧ t.absorbs at_.slot kind τ = true then
            t.absorbed id s at_ τ x x
          else .done (x, s)
    | .own (.coin law) hearers at_ ins payload τ, s =>
        if prover ∈ hearers then t.coinOnVerifier tell own s law hearers at_ τ
        else .call (.own (.coin law) hearers at_ ins payload τ) fun v => .done (v, s)
    | .own (.request service) hearers at_ ins payload τ, s =>
        .call (.own (.request service) hearers at_ ins payload τ) fun v => .done (v, s)
    | .give kind getters at_ τ x, s => .call (.give kind getters at_ τ x) fun u => .done (u, s)
    | .hear kind owner at_ τ, s => .call (.hear kind owner at_ τ) fun v => .done (v, s)
    | .begin at_, s => .call (.begin at_) fun n => .done (n, s)
    | .settle at_, s => .call (.settle at_) fun u => .done (u, s)

theorem Telling.onProver_marks (t : Telling M fns σ) (verifier : Role) (tell own : Key) :
    (t.onProver verifier tell own).PassesMarks := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Telling.onVerifier_marks (t : Telling M fns σ) (prover : Role) (tell own : Key) :
    (t.onVerifier prover tell own).PassesMarks := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The rest of a clause after an absorption, on the protocol and on a role that the stop
names: related, with the same state. -/
theorem Telling.absorbed_related (t : Telling M fns σ) {me : Role} {who : List Role}
    (named : me ∈ who) {A B : Type} {post : A × σ → B × σ → Prop} (s : σ) (at_ : Occurrence)
    (τ : V.Ty) (x : M.Val τ) (a : A) (b : B) (same : ∀ next, post (a, next) (b, next)) :
    MProj M me post
      (Marked.ofProtocol M (t.absorbed (fun why => (who, why)) s at_ τ x a))
      (t.absorbed id s at_ τ x b) := by
  unfold Telling.absorbed
  cases t.absorb s at_ τ x with
  | ok next => exact .done (same next)
  | error why => exact .stopsHere named

/-! ## The schedule of a draw, on the protocol and on a role -/

section
variable {unitTy : V.Ty} {ρ : Type} {r : Role} {who : List Role} {fnTable : FnTable M fns}
  {sourceP : ρ → Nat → Process (GSig M) (List Role × Stop) (List (M.Val unitTy) × ρ)}
  {sourceR : ρ → Nat → Program M (List (M.Val unitTy) × ρ)} {exhausted : Stop}

/-- The loop of draws of a role is a projection of the protocol's, where the sources are. -/
theorem drawWithin_projects {A : Type} (named : r ∈ who)
    {source : ρ → Process (GSig M) (List Role × Stop) (List (M.Val unitTy) × ρ)}
    {source' : ρ → Program M (List (M.Val unitTy) × ρ)}
    (sources : ∀ s, MProj M r (fun a b => a = b) (Marked.ofProtocol M (source s)) (source' s))
    (decode : List (M.Val unitTy) → Except Stop (Option A)) :
    ∀ (bound : Nat) (s : ρ),
      MProj M r (fun a b => a = b)
        (Marked.ofProtocol M (drawWithin source
          (fun units => (decode units).mapError fun why => (who, why)) (who, exhausted) bound s))
        (drawWithin source' (fun units => (decode units).mapError id) exhausted bound s)
  | 0, _ => .stopsHere named
  | bound + 1, s => by
      unfold drawWithin
      rw [Marked.ofProtocol_bind]
      refine MProj.bind M (sources s) fun a b same => ?_
      subst same
      cases decode a.1 with
      | error why => exact .stopsHere named
      | ok found =>
          cases found with
          | some value => exact .done rfl
          | none => exact drawWithin_projects named sources decode bound a.2

/-- Values drawn one after another by a role are a projection of the protocol's, where one
is. -/
theorem drawEach_projects {A : Type}
    {one : ρ → Process (GSig M) (List Role × Stop) (A × ρ)} {one' : ρ → Program M (A × ρ)}
    (each : ∀ s, MProj M r (fun a b => a = b) (Marked.ofProtocol M (one s)) (one' s)) :
    ∀ (count : Nat) (s : ρ),
      MProj M r (fun a b => a = b) (Marked.ofProtocol M (drawEach one count s))
        (drawEach one' count s)
  | 0, _ => .done rfl
  | count + 1, s => by
      unfold drawEach
      rw [Marked.ofProtocol_bind]
      refine MProj.bind M (each s) fun a b same => ?_
      subst same
      rw [Marked.ofProtocol_map]
      exact MProj.map M (drawEach_projects each count a.2) fun x y same => by rw [same]

mutual
  /-- **The schedule of a draw on a role is a projection of the schedule on the protocol**,
  with the same value and the same state, where the role's source is a projection of the
  protocol's and the protocol's stops name the role. -/
  theorem Draw.run_projects (named : r ∈ who)
      (sources : ∀ s count,
        MProj M r (fun a b => a = b) (Marked.ofProtocol M (sourceP s count)) (sourceR s count)) :
      ∀ {τ : V.Ty} (draw : Draw V fns unitTy τ) (s : ρ),
        MProj M r (fun a b => a = b)
          (Marked.ofProtocol M (draw.run M fnTable sourceP (fun why => (who, why))
            (who, exhausted) s))
          (draw.run M fnTable sourceR id exhausted s)
    | _, .decoded decoder, s => by
        unfold Draw.run
        exact drawWithin_projects named (fun s => sources s decoder.count)
          (decoder.decodeAt M fnTable) decoder.draws s
    | _, .unit, s => by
        unfold Draw.run
        rw [Marked.ofProtocol_bind]
        refine MProj.bind M (sources s 1) fun a b same => ?_
        subst same
        split
        · exact .done rfl
        · exact .stopsHere named
    | _, .units count, s => by
        unfold Draw.run
        exact sources s count
    | _, .bool index, s => by
        unfold Draw.run
        rw [Marked.ofProtocol_map]
        exact MProj.map M (Draw.run_projects named sources index s) fun x y same => by rw [same]
    | _, .empty _, _ => .done rfl
    | _, .each _ count one, s => by
        unfold Draw.run
        exact drawEach_projects (fun s => Draw.run_projects named sources one s) count s
    | _, .tuple _ parts, s => by
        unfold Draw.run
        exact Draws.run_projects named sources parts s
  theorem Draws.run_projects (named : r ∈ who)
      (sources : ∀ s count,
        MProj M r (fun a b => a = b) (Marked.ofProtocol M (sourceP s count)) (sourceR s count)) :
      ∀ {τs : Tys V.TypeKey} (draws : Draws V fns unitTy τs) (s : ρ),
        MProj M r (fun a b => a = b)
          (Marked.ofProtocol M (draws.run M fnTable sourceP (fun why => (who, why))
            (who, exhausted) s))
          (draws.run M fnTable sourceR id exhausted s)
    | _, .nil, _ => .done rfl
    | _, .cons first others, s => by
        unfold Draws.run
        rw [Marked.ofProtocol_bind]
        refine MProj.bind M (Draw.run_projects named sources first s) fun a b same => ?_
        subst same
        rw [Marked.ofProtocol_map]
        exact MProj.map M (Draws.run_projects named sources others a.2) fun x y same => by
          rw [same]
end

end

/-- **The source's law for the prover**: its part is a projection of the source on the
protocol, with the same units and the same state. -/
theorem Telling.Source.projects_prover {unitTy : V.Ty} (source : Telling.Source M σ unitTy)
    {prover verifier : Role} (apart : prover ≠ verifier) (own : Key) {hearers : List Role}
    (mem : prover ∈ hearers) (at_ : Occurrence) (s : σ × Nat) (count : Nat) :
    MProj M prover (fun a b => a = b)
      (Marked.ofProtocol M (source.onProtocol prover verifier own hearers at_ s count))
      (source.onProver verifier own at_ s count) := by
  cases source with
  | squeezed squeeze =>
      dsimp only [Telling.Source.onProtocol, Telling.Source.onProver]
      cases squeeze s.1 count with
      | error why => exact .stopsHere (by simp)
      | ok out => exact .done rfl
  | asked service ins question => exact .heard (Ne.symm apart) mem fun _ => .done rfl

/-- **And for the verifier.** -/
theorem Telling.Source.projects_verifier {unitTy : V.Ty} (source : Telling.Source M σ unitTy)
    (prover verifier : Role) (own : Key) (hearers : List Role) (at_ : Occurrence)
    (s : σ × Nat) (count : Nat) :
    MProj M verifier (fun a b => a = b)
      (Marked.ofProtocol M (source.onProtocol prover verifier own hearers at_ s count))
      (source.onVerifier own hearers at_ s count) := by
  cases source with
  | squeezed squeeze =>
      dsimp only [Telling.Source.onProtocol, Telling.Source.onVerifier]
      cases squeeze s.1 count with
      | error why => exact .stopsHere (by simp)
      | ok out => exact .done rfl
  | asked service ins question => exact .owned fun _ => .done rfl

/-- **A coin's law for the prover**: its part is a projection of the coin on the protocol,
with the same value and the same state. -/
theorem Telling.coin_projects_prover (t : Telling M fns σ) {prover verifier : Role}
    (apart : prover ≠ verifier) (tellP tellV own : Key) (s : σ) (law : V.LawKey)
    {hearers : List Role} (mem : prover ∈ hearers) (at_ : Occurrence) (τ : V.Ty) :
    MProj M prover (fun a b => (show M.Val τ from a.1) = b.1 ∧ a.2 = b.2)
      (Marked.ofProtocol M
        (t.coinOnProtocol prover verifier tellP tellV own s law hearers at_ τ))
      (t.coinOnProver verifier tellP own s law at_ τ) := by
  unfold Telling.coinOnProtocol Telling.coinOnProver
  cases t.begin s at_ law τ with
  | error why => exact .stopsHere (by simp)
  | ok begun =>
      dsimp only
      rw [Marked.ofProtocol_bind]
      refine MProj.bind M
        (Draw.run_projects (by simp)
          (fun s count => t.source.projects_prover apart own mem at_ s count) begun.1
          (begun.2, 0))
        fun a b same => ?_
      subst same
      exact .gave List.not_mem_nil
        (.passed (Ne.symm apart) List.not_mem_nil (.done ⟨rfl, rfl⟩))

/-- **And for the verifier.** -/
theorem Telling.coin_projects_verifier (t : Telling M fns σ) {prover verifier : Role}
    (apart : prover ≠ verifier) (tellP tellV own : Key) (s : σ) (law : V.LawKey)
    (hearers : List Role) (at_ : Occurrence) (τ : V.Ty) :
    MProj M verifier (fun a b => (show M.Val τ from a.1) = b.1 ∧ a.2 = b.2)
      (Marked.ofProtocol M
        (t.coinOnProtocol prover verifier tellP tellV own s law hearers at_ τ))
      (t.coinOnVerifier tellV own s law hearers at_ τ) := by
  unfold Telling.coinOnProtocol Telling.coinOnVerifier
  cases t.begin s at_ law τ with
  | error why => exact .stopsHere (by simp)
  | ok begun =>
      dsimp only
      rw [Marked.ofProtocol_bind]
      refine MProj.bind M
        (Draw.run_projects (by simp)
          (fun s count => t.source.projects_verifier prover verifier own hearers at_ s count)
          begun.1 (begun.2, 0))
        fun a b same => ?_
      subst same
      exact .passed apart List.not_mem_nil (.gave List.not_mem_nil (.done ⟨rfl, rfl⟩))

/-- **The line's pair meets the law for the prover**, the whole state its view. -/
theorem Telling.projects_prover (t : Telling M fns σ) {prover verifier : Role}
    (apart : prover ≠ verifier) (tellP tellV own : Key) :
    Projects M prover (fun s : σ => s) (t.onProtocol prover verifier tellP tellV own).marked
      (t.onProver verifier tellP own) :=
  Projects.ofEvents (t.onProver_marks verifier tellP own)
    (gave := by
      intro kind getters at_ τ x s notGetter
      refine .gave notGetter ?_
      show MProj M prover _
        (Marked.ofProtocol M (if prover = prover ∧ verifier ∈ getters ∧ _ then _ else _))
        (if verifier ∈ getters ∧ _ then _ else _)
      by_cases c : verifier ∈ getters ∧ t.absorbs at_.slot kind τ = true
      · rw [ite_eq_left ⟨rfl, c⟩, ite_eq_left c]
        exact t.absorbed_related (by simp) s at_ τ x () () fun _ => rfl
      · rw [ite_eq_right (fun h => c h.2), ite_eq_right c]
        exact .done rfl)
    (got := by
      intro kind giver getters at_ τ x s giverNe mem
      refine .got giverNe mem ?_
      show MProj M prover _ (Marked.ofProtocol M (if giver = prover ∧ _ then _ else _)) _
      rw [ite_eq_right (fun h => giverNe h.1)]
      exact .done ⟨rfl, rfl⟩)
    (passed := by
      intro kind giver getters at_ τ x s giverNe notMem
      refine .passed giverNe notMem ?_
      show MProj M prover _ (Marked.ofProtocol M (if giver = prover ∧ _ then _ else _)) _
      rw [ite_eq_right (fun h => giverNe h.1)]
      exact .done rfl)
    (owned := by
      intro kind hearers at_ ins payload τ s
      cases kind with
      | request service => exact .owned fun _ => .done ⟨rfl, rfl⟩
      | coin law =>
          show MProj M prover _ (Marked.ofProtocol M (if prover = verifier ∧ _ then _ else _)) _
          rw [ite_eq_right (fun h => apart h.1)]
          exact .owned fun _ => .done ⟨rfl, rfl⟩)
    (heard := by
      intro kind owner hearers at_ ins payload τ s ownerNe mem
      cases kind with
      | request service => exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
      | coin law =>
          show MProj M prover _ (Marked.ofProtocol M (if owner = verifier ∧ _ then _ else _))
            (if owner = verifier then _ else _)
          by_cases isV : owner = verifier
          · rw [ite_eq_left ⟨isV, mem⟩, ite_eq_left isV]
            exact t.coin_projects_prover apart tellP tellV own s law mem at_ τ
          · rw [ite_eq_right (fun h => isV h.1), ite_eq_right isV]
            exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩)
    (unheard := by
      intro kind owner hearers at_ ins payload τ s ownerNe notMem
      cases kind with
      | request service => exact .unheard ownerNe notMem fun _ => .done rfl
      | coin law =>
          show MProj M prover _ (Marked.ofProtocol M (if owner = verifier ∧ _ then _ else _)) _
          rw [ite_eq_right (fun h => notMem h.2)]
          exact .unheard ownerNe notMem fun _ => .done rfl)

/-- **And for the verifier**, the whole state its view. -/
theorem Telling.projects_verifier (t : Telling M fns σ) {prover verifier : Role}
    (apart : prover ≠ verifier) (tellP tellV own : Key) :
    Projects M verifier (fun s : σ => s) (t.onProtocol prover verifier tellP tellV own).marked
      (t.onVerifier prover tellV own) :=
  Projects.ofEvents (t.onVerifier_marks prover tellV own)
    (gave := by
      intro kind getters at_ τ x s notGetter
      refine .gave notGetter ?_
      show MProj M verifier _ (Marked.ofProtocol M (if verifier = prover ∧ _ then _ else _)) _
      rw [ite_eq_right (fun h => apart h.1.symm)]
      exact .done rfl)
    (got := by
      intro kind giver getters at_ τ x s giverNe mem
      refine .got giverNe mem ?_
      show MProj M verifier _
        (Marked.ofProtocol M (if giver = prover ∧ verifier ∈ getters ∧ _ then _ else _))
        (if giver = prover ∧ _ then _ else _)
      by_cases c : giver = prover ∧ t.absorbs at_.slot kind τ = true
      · rw [ite_eq_left ⟨c.1, mem, c.2⟩, ite_eq_left c]
        exact t.absorbed_related (by simp) s at_ τ x () x fun _ => ⟨rfl, rfl⟩
      · rw [ite_eq_right (fun h => c ⟨h.1, h.2.2⟩), ite_eq_right c]
        exact .done ⟨rfl, rfl⟩)
    (passed := by
      intro kind giver getters at_ τ x s giverNe notMem
      refine .passed giverNe notMem ?_
      show MProj M verifier _
        (Marked.ofProtocol M (if giver = prover ∧ verifier ∈ getters ∧ _ then _ else _)) _
      rw [ite_eq_right (fun h => notMem h.2.1)]
      exact .done rfl)
    (owned := by
      intro kind hearers at_ ins payload τ s
      cases kind with
      | request service => exact .owned fun _ => .done ⟨rfl, rfl⟩
      | coin law =>
          show MProj M verifier _
            (Marked.ofProtocol M (if verifier = verifier ∧ prover ∈ hearers then _ else _))
            (if prover ∈ hearers then _ else _)
          by_cases m : prover ∈ hearers
          · rw [ite_eq_left ⟨rfl, m⟩, ite_eq_left m]
            exact t.coin_projects_verifier apart tellP tellV own s law hearers at_ τ
          · rw [ite_eq_right (fun h => m h.2), ite_eq_right m]
            exact .owned fun _ => .done ⟨rfl, rfl⟩)
    (heard := by
      intro kind owner hearers at_ ins payload τ s ownerNe mem
      cases kind with
      | request service => exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
      | coin law =>
          show MProj M verifier _ (Marked.ofProtocol M (if owner = verifier ∧ _ then _ else _)) _
          rw [ite_eq_right (fun h => ownerNe h.1)]
          exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩)
    (unheard := by
      intro kind owner hearers at_ ins payload τ s ownerNe notMem
      cases kind with
      | request service => exact .unheard ownerNe notMem fun _ => .done rfl
      | coin law =>
          show MProj M verifier _ (Marked.ofProtocol M (if owner = verifier ∧ _ then _ else _)) _
          rw [ite_eq_right (fun h => ownerNe h.1)]
          exact .unheard ownerNe notMem fun _ => .done rfl)

/-- The two roles, in a list that holds both. -/
theorem Telling.blame_both {prover verifier : Role} {roles : List Role} (hasP : prover ∈ roles)
    (hasV : verifier ∈ roles) (why : Stop) : Blame roles ([prover, verifier], why) :=
  ⟨by simp, fun r m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact hasP
    · rcases List.mem_cons.mp m with rfl | m
      · exact hasV
      · cases m⟩

/-- A condition on the effects and the stops of a protocol's process is one of the process
with marks. -/
theorem Marked.ofProtocol_each {H A : Type} {onHalt : H → Prop} :
    ∀ {p : Process (GSig M) H A},
      p.Each (fun _ _ => True) (fun _ => True) (fun _ => True) onHalt →
      (Marked.ofProtocol M p).Each (fun _ _ => True) (fun _ => True) (fun _ => True) onHalt
  | .done _, _ => trivial
  | .halt _, stopped => stopped
  | .call _ _, each => ⟨trivial, fun x _ => Marked.ofProtocol_each (each.2 x trivial)⟩

/-- **The telling line blames the two roles**: its stops, of an absorption, of a draw's
schedule or of its source, name the prover and the verifier. -/
theorem Telling.blames (t : Telling M fns σ) (prover verifier : Role) (tellP tellV own : Key)
    {roles : List Role} (hasP : prover ∈ roles) (hasV : verifier ∈ roles) :
    (t.onProtocol prover verifier tellP tellV own).marked.Blames roles := by
  intro op s
  cases op with
  | «begin» o at_ => exact ⟨trivial, fun _ _ => trivial⟩
  | settle o at_ => exact ⟨trivial, fun _ _ => trivial⟩
  | event op =>
      cases op with
      | flow kind giver getters at_ τ x =>
          refine ⟨trivial, fun u _ => ?_⟩
          show Process.Each _ _ _ _ (Marked.ofProtocol M (if _ then _ else _))
          split
          · unfold Telling.absorbed
            cases t.absorb s at_ τ x with
            | ok next => exact trivial
            | error why => exact Telling.blame_both hasP hasV why
          · exact trivial
      | given kind owner hearers at_ ins payload τ =>
          cases kind with
          | request service => exact ⟨trivial, fun _ _ => trivial⟩
          | coin law =>
              show Process.Each _ _ _ _ (Marked.ofProtocol M (if _ then _ else _))
              split
              · refine Marked.ofProtocol_each ?_
                unfold Telling.coinOnProtocol
                cases t.begin s at_ law τ with
                | error why => exact Telling.blame_both hasP hasV why
                | ok begun =>
                    refine Process.Each.bind
                      (Draw.run_each (M := M) (onHalt := Blame roles)
                        (fun s count => ?_)
                        (fun _ _ why _ => Telling.blame_both hasP hasV why)
                        (Telling.blame_both hasP hasV _) (Telling.blame_both hasP hasV _)
                        begun.1 (begun.2, 0))
                      fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩
                    unfold Telling.Source.onProtocol
                    cases t.source with
                    | squeezed squeeze =>
                        dsimp only
                        cases squeeze s.1 count with
                        | ok out => exact trivial
                        | error why => exact Telling.blame_both hasP hasV why
                    | asked service ins question => exact ⟨trivial, fun _ _ => trivial⟩
              · exact ⟨trivial, fun _ _ => trivial⟩

/-! ## What the line shows of one event

For an automaton over the protocol's events: a flow is shown as itself; a coin of the verifier
that the prover hears is shown as the two tells, after draws that give no flow; every other
value that the world gives is shown as itself. These are the line's facts at one clause, from
which a fact about every run under the line is lifted (`Channel.marked_follows`). -/

section
variable {Q : Type} {allowed : Q → GOp M → Prop}
  {next : Q → (op : GOp M) → (GSig M).Reply op → Q}

/-- **A flow under the line is itself**: the clause follows an automaton that allows the flow,
and ends where the flow moves it. -/
theorem Telling.onProtocol_flow (t : Telling M fns σ) (prover verifier : Role)
    (tellP tellV own : Key) {kind : FlowKind} {giver : Role} {getters : List Role}
    {at_ : Occurrence} {τ : V.Ty} {x : M.Val τ} (s : σ) (q : Q)
    {onDone : Q → Unit × σ → Prop}
    (here : allowed q (.flow kind giver getters at_ τ x))
    (after : ∀ s', onDone (next q (.flow kind giver getters at_ τ x) ()) ((), s')) :
    Process.Follows (fun _ _ => True) allowed next onDone (fun _ _ => True) q
      ((t.onProtocol prover verifier tellP tellV own).clause
        (.flow kind giver getters at_ τ x) s) := by
  refine ⟨here, fun u _ => ?_⟩
  show Process.Follows _ _ _ _ _ _ (if _ then _ else _)
  split
  · unfold Telling.absorbed
    cases t.absorb s at_ τ x with
    | ok next => exact after _
    | error why => exact trivial
  · exact after _

/-- **A coin of the verifier that the prover hears is shown as the two tells**: for an
automaton that a value given by the world leaves where it is, the clause follows it where it
allows the prover's tell and then the verifier's, of whatever value the line draws, and ends
where the two move it. -/
theorem Telling.onProtocol_told (t : Telling M fns σ) {prover verifier : Role}
    (tellP tellV own : Key)
    (quiet : ∀ q kind o hearers at_ ins payload τ,
      allowed q (.given kind o hearers at_ ins payload τ) ∧
        ∀ v, next q (.given kind o hearers at_ ins payload τ) v = q)
    {law : V.LawKey} {owner : Role} {hearers : List Role} {at_ : Occurrence} {ins : List V.Ty}
    {payload : HList M.Val ins} {τ : V.Ty} (told : owner = verifier ∧ prover ∈ hearers)
    (s : σ) (q : Q) {onDone : Q → M.Val τ × σ → Prop}
    (tells : ∀ v : M.Val τ,
      allowed q (.flow .message prover [] (at_.under (.line tellP)) τ v) ∧
        allowed (next q (.flow .message prover [] (at_.under (.line tellP)) τ v) ())
          (.flow .message verifier [] (at_.under (.line tellV)) τ v) ∧
        ∀ s', onDone
          (next (next q (.flow .message prover [] (at_.under (.line tellP)) τ v) ())
            (.flow .message verifier [] (at_.under (.line tellV)) τ v) ()) (v, s')) :
    Process.Follows (fun _ _ => True) allowed next onDone (fun _ _ => True) q
      ((t.onProtocol prover verifier tellP tellV own).clause
        (.given (.coin law) owner hearers at_ ins payload τ) s) := by
  show Process.Follows _ _ _ _ _ _ (if _ then _ else _)
  rw [ite_eq_left told]
  unfold Telling.coinOnProtocol
  cases t.begin s at_ law τ with
  | error why => exact trivial
  | ok begun =>
      have given : ∀ op : GOp M,
          (∃ kind owner hearers at_ ins payload τ,
            op = GOp.given kind owner hearers at_ ins payload τ) →
          allowed q op ∧ ∀ reply, next q op reply = q := by
        rintro _ ⟨kind, o, heard, at', ins', payload', τ', rfl⟩
        exact quiet q kind o heard at' ins' payload' τ'
      have drawn : (begun.1.run M t.fnTable
          (t.source.onProtocol prover verifier own hearers at_)
          (fun why => ([prover, verifier], why))
          ([prover, verifier], Telling.exhaustedAt own at_) (begun.2, 0)).Each
          (fun _ _ => True)
          (fun op => ∃ kind owner hearers at_ ins payload τ,
            op = GOp.given kind owner hearers at_ ins payload τ)
          (fun _ => True) (fun _ => True) := by
        refine Draw.run_each (M := M) (fun s count => ?_) (fun _ _ _ _ => trivial) trivial
          trivial begun.1 (begun.2, 0)
        unfold Telling.Source.onProtocol
        cases t.source with
        | squeezed squeeze =>
            dsimp only
            cases squeeze s.1 count with
            | ok out => exact trivial
            | error why => exact trivial
        | asked service ins question => exact ⟨⟨_, _, _, _, _, _, _, rfl⟩, fun _ _ => trivial⟩
      refine Process.Follows.bind (Process.Each.followsAt q given _ drawn) fun q' out kept => ?_
      obtain ⟨rfl, _⟩ := kept
      obtain ⟨first, second, after⟩ := tells out.1
      exact ⟨first, fun _ _ => ⟨second, fun _ _ => after _⟩⟩

/-- **Every other value that the world gives is itself under the line**: a request, and a
coin that is not the verifier's with the prover among its hearers. -/
theorem Telling.onProtocol_given (t : Telling M fns σ) (prover verifier : Role)
    (tellP tellV own : Key) {kind : GivenKind V} {owner : Role} {hearers : List Role}
    {at_ : Occurrence} {ins : List V.Ty} {payload : HList M.Val ins} {τ : V.Ty}
    (kept : ∀ law, kind = .coin law → ¬(owner = verifier ∧ prover ∈ hearers))
    (s : σ) (q : Q) {onDone : Q → M.Val τ × σ → Prop}
    (here : allowed q (.given kind owner hearers at_ ins payload τ))
    (after : ∀ v, onDone (next q (.given kind owner hearers at_ ins payload τ) v) (v, s)) :
    Process.Follows (fun _ _ => True) allowed next onDone (fun _ _ => True) q
      ((t.onProtocol prover verifier tellP tellV own).clause
        (.given kind owner hearers at_ ins payload τ) s) := by
  cases kind with
  | request service => exact ⟨here, fun v _ => after v⟩
  | coin law =>
      show Process.Follows _ _ _ _ _ _ (if _ then _ else _)
      rw [ite_eq_right (kept law rfl)]
      exact ⟨here, fun v _ => after v⟩

end

/-- **What the prover runs of a telling line**, from a start. -/
def Telling.proverLine (t : Telling M fns σ) (verifier : Role) (tell own : Key)
    (start : Except Stop σ) : RoleLine M where
  ρ := σ
  start := start
  channel := t.onProver verifier tell own

/-- **What the verifier runs of a telling line**, from a start. -/
def Telling.verifierLine (t : Telling M fns σ) (prover : Role) (tell own : Key)
    (start : Except Stop σ) : RoleLine M where
  ρ := σ
  start := start
  channel := t.onVerifier prover tell own

/-- **A telling line as a line of a scheme**, from a start that the two roles share: the whole
state is each role's view, and the laws are the telling line's. -/
def Telling.line (t : Telling M fns σ) {prover verifier : Role} (apart : prover ≠ verifier)
    (tellP tellV own : Key) (start : Except Stop σ) : Line M prover verifier where
  σ := σ
  start := start
  onProtocol := (t.onProtocol prover verifier tellP tellV own).marked
  onProver := t.proverLine verifier tellP own start
  onVerifier := t.verifierLine prover tellV own start
  viewP := fun s => s
  viewV := fun s => s
  startP := by cases start <;> rfl
  startV := by cases start <;> rfl
  proverLaw := t.projects_prover apart tellP tellV own
  verifierLaw := t.projects_verifier apart tellP tellV own
  blames := t.blames prover verifier tellP tellV own (by simp) (by simp)

end

end Zkc.Core
