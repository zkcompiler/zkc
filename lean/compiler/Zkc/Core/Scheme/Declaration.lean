module

public import Zkc.Core.Program.Identity

@[expose] public section

/-!
The declaration of a scheme, as a record.
-/

namespace Zkc.Core

/-! ## Schemes -/

inductive RoleKind where
  /-- A role that runs when a proof is made or checked. Which online role proves and which
  verifies is computed from the shape. -/
  | online
  /-- A role whose messages were published before. -/
  | offline
  /-- A role that an ideal service plays. -/
  | service
deriving DecidableEq, Repr

/-- A module of the source at its static arguments, as a scheme names one (a suite, a
layout, a commitment scheme): the definition of each member that a line applies, by the
key of the member in its interface. The definitions are functions of the admitted program.
Optional `lawMembers` entries bind `(slot, canonicalLawKeyBytes, defKey)` so overloaded
distribution slots such as `SuiteSlot.decode` can select distinct decoders for distinct
sampling laws that share one Core signature. -/
structure ModuleRef where
  members : List (Key × Key)
  lawMembers : List (Key × List Nat × Key) := []
deriving DecidableEq, Repr

/- The slots of a `Suite` module reference: the members of the source's `Suite`, one for one.
A slot with several members (the leaves of the suite's unit layout, `squeeze` at each reach
of a coin, the decoders) is told apart by the headers of the admitted functions; a decoder may also be
bound to a sampling law by `ModuleRef.lawMembers`. -/
namespace SuiteSlot
  /-- `[.seq (.fin 256) none] → [stateTy]`: the state from the bytes of the session. -/
  def start : Key := ⟨0⟩
  /-- `[stateTy, .seq unitTy none] → [stateTy]`: the state after units. -/
  def absorb : Key := ⟨1⟩
  /-- `[τ] → [.seq unitTy none]`: the writer of a leaf of the suite's unit layout, one for
  each leaf type (as `LayoutSlot.write`). -/
  def unitWrite : Key := ⟨2⟩
  /-- `[.seq unitTy none] → [Option (τ, nat)]`: the reader of that leaf (as
  `LayoutSlot.read`). -/
  def unitRead : Key := ⟨3⟩
  /-- `[stateTy] → [(stateTy, .seq unitTy (some count))]`: the state after a coin and the
  units of the coin, one for each reach that a coin has. -/
  def squeeze : Key := ⟨4⟩
  /-- `[.seq unitTy (some count)] → [Option τ]`: a decoder of the units of one draw, a value
  or nothing. -/
  def decode : Key := ⟨5⟩
end SuiteSlot

/- Standard member slot keys for a proof `Layout` module reference.
Overloaded slots (`write`, `read`, `equal`) are disambiguated by their admitted header types. -/
namespace LayoutSlot
  /-- `[τ] → [.seq unitTy none]`, one for each leaf type `τ` (an index type `fin bound`, which
  is the natural below that bound, or a nominal type). -/
  def write : Key := ⟨0⟩
  /-- `[.seq unitTy none] → [Option (τ, nat)]`, one for each leaf type `τ`: the value and the
  number of units that it took, or nothing. It cannot stop. -/
  def read : Key := ⟨1⟩
  /-- `[τ, τ] → [.bool]` (equality predicate for carried draw comparison) -/
  def equal : Key := ⟨2⟩
end LayoutSlot

/-- How a scheme is made from its protocol: run as it is between online roles, derived
with a Fiat–Shamir suite module (an optional published session tag, and for a decoder of the
suite, by the key of its definition, the bound on the draws of one value: a decoder with no
entry has the bound `1`), or authored in source. -/
inductive Construction where
  | interactive
  | derived (suite : ModuleRef) (sessionTag : Option (List Nat) := none)
      (draws : List (Key × Nat) := [])
  | authored
deriving DecidableEq, Repr

/-- The layout of a proof: its module, the sites whose values the proof carries, and the
sites whose values are recovered, each by a member of the module. -/
structure Layout where
  module : ModuleRef
  carry : List Site
  recover : List (Site × Key)
deriving DecidableEq, Repr

/-- A grind: the number of bits, at the sites that it guards. -/
structure Grind where
  bits : Nat
  sites : List Site
deriving DecidableEq, Repr

/- The member slots of a commitment module. `opening` and `check` are generic in the number
of rows: a module has one definition of each for each number, found by its signature. -/
namespace CommitSlot
  /-- `[proverKey, data, blinding] → [(digest, state)]` -/
  def commit : Key := ⟨0⟩
  /-- `[proverKey, state, [position; n]] → [proof]`, one for each `n` -/
  def opening : Key := ⟨1⟩
  /-- `[verifierKey, digest, [position; n], [row; n], proof] → [bool]`, one for each `n` -/
  def check : Key := ⟨2⟩
end CommitSlot

/-- A commitment of a scheme, which is one instance of a service: the name of the sealed type
of its token; the keys of its three requests in the protocol (`commit`, `opening`, `check`);
the definition of its kind's `answer`, from data and a position to a row; its module, whose
members answer the requests; and the sites of the keys of the prover and of the verifier when
they are values of the run. -/
structure Commitment where
  name : Key
  commit : Key
  opening : Key
  check : Key
  answer : Key
  scheme : ModuleRef
  proverKey : Option Site
  verifierKey : Option Site
deriving DecidableEq, Repr

/-- A value pinned at a site: the hash and its digest. -/
structure Pin where
  site : Site
  hash : Key
  digest : List Nat
deriving DecidableEq, Repr

/-- The declaration of a scheme: the entry, the kind of each role, the construction (one), the
prover when it is written, the layout, the retry (its bound and the site of its attempt), the
definitions that derive the samples (the declared sampler at each reach of a sampled coin;
none where the scheme derives no sample), and the grinds, commitments and
pins. A scheme's context is no field: it is inputs of the entry, which both roles hold. A role
that an ideal service plays is a role of that kind. -/
structure Declaration where
  key : Key
  entry : Key
  kinds : List RoleKind
  construction : Construction
  prover : Option Role
  layout : Option Layout
  retry : Option (Nat × Site)
  samples : List Key
  grinds : List Grind
  commits : List Commitment
  pins : List Pin
  /-- Optional application context bytes bound into the deployment identity. -/
  application : List Nat := []
deriving DecidableEq, Repr

/-- The definitions of a module, including any law-specific bindings. -/
def ModuleRef.definitions (m : ModuleRef) : List Key :=
  m.members.map (·.2) ++ m.lawMembers.map (·.2.2)

/-- The definitions that a declaration names: those of its suite, of its layout and of its
commitments with the `answer` of each one's kind, those that recover values, and those that
derive the samples. -/
def Declaration.definitions (declaration : Declaration) : List Key :=
  (match declaration.construction with
    | .interactive => []
    | .derived suite _ _ => suite.definitions
    | .authored => []) ++
  (match declaration.layout with
    | none => []
    | some layout => layout.module.definitions ++ layout.recover.map (·.2)) ++
  declaration.samples ++
  declaration.commits.flatMap fun line => line.answer :: line.scheme.definitions

end Zkc.Core
