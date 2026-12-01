module

public import Zkc.Core.Projection.Channels

@[expose] public section

/-!
A line of a scheme, and a list of lines.

A line that changes the events of a protocol is three channels and what relates them. What one
role runs of it is a `RoleLine`: the type of the role's state, the state before the run, the
role's channel, and the keys under which the role tells a value to the lines below (named by
the line's author: no field says that the channel tells under these keys and no others). A
role makes its `RoleLine`s from its own inputs. A `Line` is what a statement speaks of: the
protocol's state, start and channel, the two roles' `RoleLine`s, the view that each role has
of the protocol's state (the whole state, in every line that exists: none has a state that a
role does not hold), and, as fields, that each role's start is its view of the protocol's
start, the law of the pair of channels at one effect for each role, and that a stop of the
protocol's channel names the prover or the verifier. So a list of lines holds no line without
its law.

A list is in the order of the composition, the line nearest to the program first. A role under
a list of `RoleLine`s is its process under each line's channel in turn (`underRoles`); a start
that fails is a stop before anything runs. The protocol under a list of `Line`s is the same on
the protocol's channels (`underLines`), a failed start naming both roles. The states of the
lines at the end are not kept: nothing reads them, and a product of them typed by the list
would make every statement depend on the list's length.

For every list: each role under the role-side list is a projection, with marks, of the
protocol under the list (`underLines_prover`, `underLines_verifier`), and a protocol whose
stops name a role of a list that holds the prover and the verifier stops only so under the
lines (`underLines_blames`). Each is by induction over the list, from the line's law lifted
once (`MProj.under`), so no combination of lines has a proof of its own. The last has a
premise that no theorem gives for a typed program yet (that the protocol's own stops name a
role of the protocol), so nothing applies it.

Not a line in this sense: the transport of the proof, which changes no event of the protocol;
the retry, which is a function on a process and no channel; and the sampler, which is the
prover's alone. A scheme puts them around the list, in that order.

The record fits a line whose stops name the prover or the verifier and whose channels are
between two copies of one signature. A line of a role outside the two, and a line that changes
the type of an event, are not built and may change it.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- **What one role runs of a line**: the role's state, the state before the run, or the stop
of what computes it, the role's channel, and the keys under which this side tells a value to
the lines below. -/
structure RoleLine where
  ρ : Type
  start : Except Stop ρ
  channel : Channel (RSig M) (RSig M) Stop ρ
  tells : List Key

/-- **A line of a scheme**, for a prover and a verifier: the protocol's state, start and
channel, each role's side with its view of the protocol's state, and the three things that a
statement about a deployed role needs of it. -/
structure Line (prover verifier : Role) where
  σ : Type
  start : Except Stop σ
  onProtocol : Channel (MarkedSig M) (MarkedSig M) (List Role × Stop) σ
  onProver : RoleLine M
  onVerifier : RoleLine M
  viewP : σ → onProver.ρ
  viewV : σ → onVerifier.ρ
  startP : onProver.start = start.map viewP
  startV : onVerifier.start = start.map viewV
  proverLaw : Projects M prover viewP onProtocol onProver.channel
  verifierLaw : Projects M verifier viewV onProtocol onVerifier.channel
  blames : onProtocol.Blames [prover, verifier]

variable {M} {prover verifier : Role}

/-- A role's process under one line: from the line's start, under its channel; the state at
the end is dropped. A start that fails is the stop. -/
def RoleLine.under (l : RoleLine M) {A : Type} (q : Program M A) : Program M A :=
  match l.start with
  | .error why => .halt why
  | .ok s => (l.channel.run q s).map (·.1)

/-- **A role's process under a list of lines**, the nearest to the program first. -/
def underRoles {A : Type} : List (RoleLine M) → Program M A → Program M A
  | [], q => q
  | l :: ls, q => underRoles ls (l.under q)

/-- The keys under which the lines of a list tell. -/
def tellers (ls : List (RoleLine M)) : List Key := ls.flatMap (·.tells)

/-- The protocol under one line. A start that fails names both roles: each computes it. -/
def Line.under (l : Line M prover verifier) {A : Type} (p : Marked M A) : Marked M A :=
  match l.start with
  | .error why => .halt ([prover, verifier], why)
  | .ok s => (l.onProtocol.run p s).map (·.1)

/-- **The protocol under a list of lines**, the nearest to the program first. -/
def underLines {A : Type} : List (Line M prover verifier) → Marked M A → Marked M A
  | [], p => p
  | l :: ls, p => underLines ls (l.under p)

/-- The prover under a line's side is a projection of the protocol under the line. -/
theorem Line.under_prover (l : Line M prover verifier) {A B : Type} {post : A → B → Prop}
    {p : Marked M A} {q : Program M B} (h : MProj M prover post p q) :
    MProj M prover post (l.under p) (l.onProver.under q) := by
  unfold Line.under RoleLine.under
  rw [l.startP]
  cases l.start with
  | error why => exact .stopsHere (by simp)
  | ok s => exact MProj.map M (MProj.under l.proverLaw h s) fun _ _ rel => rel.1

/-- And the verifier. -/
theorem Line.under_verifier (l : Line M prover verifier) {A B : Type} {post : A → B → Prop}
    {p : Marked M A} {q : Program M B} (h : MProj M verifier post p q) :
    MProj M verifier post (l.under p) (l.onVerifier.under q) := by
  unfold Line.under RoleLine.under
  rw [l.startV]
  cases l.start with
  | error why => exact .stopsHere (by simp)
  | ok s => exact MProj.map M (MProj.under l.verifierLaw h s) fun _ _ rel => rel.1

/-- **For every list of lines, the prover under its sides of the lines is a projection, with
marks, of the protocol under the lines.** -/
theorem underLines_prover {A B : Type} {post : A → B → Prop} :
    ∀ (ls : List (Line M prover verifier)) {p : Marked M A} {q : Program M B},
      MProj M prover post p q →
        MProj M prover post (underLines ls p) (underRoles (ls.map (·.onProver)) q)
  | [], _, _, h => h
  | l :: ls, _, _, h => underLines_prover ls (l.under_prover h)

/-- **And the verifier.** -/
theorem underLines_verifier {A B : Type} {post : A → B → Prop} :
    ∀ (ls : List (Line M prover verifier)) {p : Marked M A} {q : Program M B},
      MProj M verifier post p q →
        MProj M verifier post (underLines ls p) (underRoles (ls.map (·.onVerifier)) q)
  | [], _, _, h => h
  | l :: ls, _, _, h => underLines_verifier ls (l.under_verifier h)

/-- Under one line, a protocol whose stops name a role of a list that holds the prover and the
verifier stops naming one. -/
theorem Line.under_blames (l : Line M prover verifier) {roles : List Role}
    (hasP : prover ∈ roles) (hasV : verifier ∈ roles) {A : Type} {p : Marked M A}
    (own : p.Each (fun _ _ => True) (fun _ => True) (fun _ => True) (Blame roles)) :
    (l.under p).Each (fun _ _ => True) (fun _ => True) (fun _ => True) (Blame roles) := by
  have within : ∀ r ∈ [prover, verifier], r ∈ roles := fun r mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact hasP
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact hasV
      · cases mem
  unfold Line.under
  cases l.start with
  | error why => exact ⟨by simp, within⟩
  | ok s =>
      exact Process.Each.map _
        (Process.Each.mono (fun _ _ allowed => allowed) (fun _ at_ => at_) (fun _ _ => trivial)
          (fun _ named => named) ((l.blames.mono within).run p s own))

/-- **For every list of lines, a protocol whose stops name a role of the protocol stops only so
under the lines**, where the prover and the verifier are roles of the protocol. -/
theorem underLines_blames {roles : List Role} (hasP : prover ∈ roles) (hasV : verifier ∈ roles)
    {A : Type} :
    ∀ (ls : List (Line M prover verifier)) {p : Marked M A},
      p.Each (fun _ _ => True) (fun _ => True) (fun _ => True) (Blame roles) →
        (underLines ls p).Each (fun _ _ => True) (fun _ => True) (fun _ => True) (Blame roles)
  | [], _, own => own
  | l :: ls, _, own => underLines_blames hasP hasV ls (l.under_blames hasP hasV own)

end

end Zkc.Core
