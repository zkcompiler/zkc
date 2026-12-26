module

public import Demonstrandum.Theory.Opening.SumOracle
public import Demonstrandum.Theory.Oracle.Ideal
public import Demonstrandum.Bridge.World.RandomOracle
public import Demonstrandum.Bridge.World.Services

/-!
# A table of ideal hash services, and the route of a deployment

**The acceptance of a proof on a line of wire messages** (`wireAccepts`), at a cache of the
line's hash and a state of the primitive's world: where the proof reads as wire messages, their
hearing replayed at the cells of the line, then the check of the occurrences of the transcript
under the world; a proof that reads as no message is rejected. A deployment from a source game
(`deployedFrom`) is the route with no target that an entry to the game over wire messages, the
transfer of that game, the author's evidence at the ideal game and the bound of the provider's
game make.

A hash that a unit provides as an ideal service (`HashService`) is a random function of its
input, installed by its recipe (`HashService.service`). Of a list of hashes, a query is an input
of one of them (`HashService.Asked`); the primitive is their random functions side by side
(`HashService.spec`); each hash has its own counted class (`HashService.classes`); and an
operation of one of them is projected to its query (`HashService.project`).

A table of services (`ServiceTable`) is a view of an assembly: the line's service, then a list
of hash services (`ServiceTable.assembly`, `ServiceTable.model`, `ServiceTable.prim`,
`ServiceTable.state`). The built player asks draws and the primitive beside the line's table
(`ServiceTable.Oracles`). Its handler (`ServiceTable.handler`) asks a cell for an operation of
the line's service, the primitive for an operation of a hash, and draws for any other operation,
which is a sample (`ServiceTable.paid_or_sample`). The player built from a player of the model
(`ServiceTable.toPlayer`) is counted at the budget that `ServiceTable.counts` gives.

The joint cache of a list of hashes splits at the first hash: an operation of the first is
answered by its service at its own cache (`HashService.ask_first`), and any other by the rest,
with the first cache as it was (`HashService.ask_later`). So an operation of any hash is answered
by the service of that hash at its place in the installation, and every other cache is kept
(`HashService.served`). Each counted class has a hash responsible for it
(`HashService.responsible`); where the classes are apart from each other and from the cells, that
hash is the one found at the class (`HashService.unique`, `HashService.service_counted`).

SKELETON: real.
-/

@[expose] public section

/-! ## Deployment and the table of independent ideal services -/

namespace Demonstrandum.Opening

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp


section Deployed

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload Evidence : Label → Type}
  {Claim View Output : Type} [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]
  (P : Opening.Rules prim Com Payload Position Reply Evidence)

/-- **The acceptance of a proof on a line of wire messages**, at a cache of the line's hash and a
state of the primitive's world: where the proof reads as wire messages, the hearing of the wire
replayed at the cells of the line, with the coins of each block drawn from its cell, and then the
check of the occurrences of the transcript under the world; a proof that reads as no message, or
a replay that reaches no transcript, is a rejection. -/
noncomputable def wireAccepts {X Wire : Type} [DecidableEq X]
    (wire : Claim → Hearing Wire CoinType Coin
      (Opening.Transcript Com Position Reply Evidence View Output))
    (line : Line Claim Wire X) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (input : Claim × Option (List Wire))
    (lineCache : (X →ₒ drawing.Seed).QueryCache) (worldState : τ) : ProbComp Bool :=
  match input.2 with
  | none => pure false
  | some said => do
    let replayed ← (replay drawing.draw
      (fun before => (X →ₒ drawing.Seed).randomOracle (line.write (input.1, before)))
      (wire input.1) [] said).run' lineCache
    match replayed with
    | none => pure false
    | some (_, transcript) =>
      (P.verdict (Message := Wire) (CoinType := CoinType) (Coin := Coin) world (fun _ => False)
        worldState input.1 [] transcript ()).run' worldState

/-- **The route of a deployment from a source game, with no target**: an entry from the source
to the game over wire messages, the transfer of that game to the ideal game and the provider's
game, the author's evidence at the ideal game, and the bound of the provider's game as a
certificate with no problem (`Opening.deploy`). -/
noncomputable def deployedFrom {Wire Bytes : Type} [DecidableEq Bytes] {source : Game}
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (wire : Claim → Hearing Wire CoinType Coin
      (Opening.Transcript Com Position Reply Evidence View Output))
    (line : Line Claim Wire Bytes) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop)
    (tariff : Label → Nat) (count work : Nat)
    (entry : Route source [P.overWire drawing world start classes valid wire line])
    (transfer : Route (P.overWire drawing world start classes valid wire line)
      [names.idealGame Com P.read drawing valid, P.game tariff count work world start classes])
    (evidence : Route (names.idealGame Com P.read drawing valid) [])
    (bound : Route (P.game tariff count work world start classes) []) : Route source [] :=
  entry.substitute (Opening.deploy transfer evidence ⟨[], bound⟩)

end Deployed

section Table

/-- A hash that a unit of a library provides as an ideal service: a random function of its input. -/
structure HashService {v : Vocabulary} (I : Interpretation v) where
  /-- The type of the inputs of the hash. -/
  Input : Type
  /-- The type of the digests of the hash. -/
  Digest : Type
  /-- Equality of inputs is decided. -/
  [inputs : DecidableEq Input]
  /-- A digest can be drawn uniformly. -/
  [draws : SampleableType Digest]
  /-- The name of the service. -/
  name : Key
  /-- The entry of the budget of a goal that bounds the queries of this service. -/
  charge : Key
  /-- The class under which the game of the interface counts them. -/
  counted : Key
  /-- The ports of the service. -/
  ports : List PortName
  /-- The port of the service: an operation of its ports asks the hash at an input, and the
  type of its reply is that of a digest. -/
  port : Ideal.Port I (ports.map (·.operation)) Input Digest

namespace HashService

variable {v : Vocabulary} {I : Interpretation v}

attribute [instance] HashService.inputs HashService.draws

/-- The recipe of a hash's service: a random oracle at its name, its charge, its ports and its
port. -/
def service (hash : HashService I) : Ideal.Recipe I :=
  .oracle hash.name hash.charge hash.ports hash.port

/-- The hash whose service a recipe is, counted under a class. -/
def ofRecipe (counted : Key) : Ideal.Recipe I → HashService I
  | @Ideal.Recipe.oracle _ _ name charge ports Input Digest equal draw port =>
    { Input, Digest, inputs := equal, draws := draw, name, charge, counted, ports, port }

/-- Every service is that of a hash. -/
theorem service_ofRecipe (counted : Key) (recipe : Ideal.Recipe I) :
    (ofRecipe counted recipe).service = recipe := by
  cases recipe
  rfl

/-- What is asked of a list of hashes: an input of one of them. -/
def Asked : List (HashService I) → Type
  | [] => PEmpty
  | hash :: rest => hash.Input ⊕ Asked rest

/-- **The primitive of a list of hashes**: one random function for each, side by side, as
`Rules.sum` puts the primitives of two commitments side by side. Of the empty list, nothing. -/
def spec : (hashes : List (HashService I)) → OracleSpec.{0, 0} (Asked hashes)
  | [] => []ₒ
  | hash :: rest => (hash.Input →ₒ hash.Digest) + spec rest

/-- Equality of what is asked of a list of hashes is decided, as equality of the inputs of each
hash is. -/
instance decideAsked : (hashes : List (HashService I)) → DecidableEq (Asked hashes)
  | [] => fun asked => nomatch asked
  | hash :: rest =>
    letI := decideAsked rest
    inferInstanceAs (DecidableEq (hash.Input ⊕ Asked rest))

/-- The answer of the primitive of a list of hashes at a query can be drawn uniformly: it is a
digest of the hash asked. -/
instance drawAnswer : (hashes : List (HashService I)) → (asked : Asked hashes) →
    SampleableType ((spec hashes).Range asked)
  | [], asked => nomatch asked
  | hash :: _, .inl _ => inferInstanceAs (SampleableType hash.Digest)
  | _ :: rest, .inr asked => drawAnswer rest asked

/-- The state of the services of a list at one cache of the primitive: to each its own part. -/
def states : (hashes : List (HashService I)) → (spec hashes).QueryCache →
    (Ideal.together ((hashes.map service).map Ideal.Recipe.install)).State
  | [], _ => ()
  | hash :: rest, cache =>
    ((⟨fun asked => cache (.inl asked)⟩ : (hash.Input →ₒ hash.Digest).QueryCache),
      states rest ⟨fun asked => cache (.inr asked)⟩)

/-- One counted class for each service: the queries of that service and no other's. -/
def classes : (hashes : List (HashService I)) → List (Key × (Asked hashes → Bool))
  | [] => []
  | hash :: rest => (hash.counted, Sum.elim (fun _ => true) fun _ => false) ::
      (classes rest).map fun entry => (entry.1, Sum.elim (fun _ => false) entry.2)

/-- The operations that the services of a list provide. -/
def operations (hashes : List (HashService I)) : List OperationKey :=
  hashes.flatMap fun hash => hash.ports.map (·.operation)

/-- The query that an operation of one of the services asks, with the type of its answer. -/
def project : (hashes : List (HashService I)) →
    (op : { op : Operation I // within (operations hashes) op = true }) →
    { asked : Asked hashes // (spec hashes).Range asked = El I.carrier op.val.reply }
  | [], op => absurd op.property Bool.false_ne_true
  | hash :: rest, op =>
    if own : within (hash.ports.map (·.operation)) op.val = true then
      let input := hash.port.project ⟨op.val, own⟩
      ⟨.inl input.val, input.property⟩
    else
      let asked := project rest ⟨op.val, by
        have either : (hash.ports.map (·.operation) ++ operations rest).contains
          op.val.declaration.key = true := op.property
        rw [List.contains_append, Bool.or_eq_true] at either
        exact either.resolve_left own⟩
      ⟨.inr asked.val, asked.property⟩

end HashService

/-- A view of a concrete assembly: the line's hash, and the hashes of its commitments. -/
structure ServiceTable (v : Vocabulary) (X Seed : Type) where
  /-- The library of the assembly. -/
  library : Library v
  /-- The sampling of the library's interpretation. -/
  sampling : Sampling library.interpretation
  /-- The name of the line's service. -/
  lineName : Key
  /-- The entry of the budget of a goal that bounds the queries of the line's service. -/
  lineCharge : Key
  /-- The ports of the line's service. -/
  linePorts : List PortName
  /-- The port of the line's service: an operation of its ports asks the line's hash at a key
  of the line's table, and the type of its reply is that of a seed. -/
  linePort : Ideal.Port library.interpretation (linePorts.map (·.operation)) X Seed
  /-- The hashes of the commitments, in order. -/
  hashes : List (HashService library.interpretation)

namespace ServiceTable

variable {v : Vocabulary} {X Seed : Type} [DecidableEq X] [SampleableType Seed]
  (a : ServiceTable v X Seed)

/-- The recipe of the line's service: a random oracle at its name, its charge, its ports and its
port. -/
def lineService : Ideal.Recipe a.library.interpretation :=
  .oracle a.lineName a.lineCharge a.linePorts a.linePort

/-- The line's service, then the hashes in their order. -/
def assembly : Assembly v :=
  ⟨a.library, a.sampling, a.lineService :: a.hashes.map HashService.service⟩

/-- The model of the assembly. -/
abbrev model := a.assembly.model

/-- The primitive of all the hashes of commitments. -/
abbrev prim := HashService.spec a.hashes

/-- The state of the model at a cache of the line's hash and one of the primitive. -/
def state (lineCache : (X →ₒ Seed).QueryCache) (hashCache : a.prim.QueryCache) :
    a.model.world.State :=
  a.model.state [] [] (lineCache, HashService.states a.hashes hashCache)

/-- What the model's player asks: the operations that the model lets a player ask. -/
abbrev PlayerSpec := restrict a.model.interpretation (within a.model.asked)

/-- What the built player asks: draws and the primitive, beside the line's table. -/
abbrev Oracles := (unifSpec + a.prim) + Table X Seed

/-- An operation that the model's player asks and that no service provides is a sample. -/
theorem paid_or_sample (op : Operation a.model.interpretation)
    (asked : within a.model.asked op = true)
    (unpaid : ¬ within (a.linePorts.map (·.operation)) op = true)
    (unhashed : ¬ within (HashService.operations a.hashes) op = true) :
    within [Core.sample.key] op = true := by
  have provided : ∀ hashes : List (HashService a.library.interpretation),
      ((hashes.map HashService.service).map Ideal.Recipe.install).flatMap (·.provides) =
        HashService.operations hashes := by
    intro hashes
    induction hashes with
    | nil => rfl
    | cons hash rest ih => exact congrArg (hash.ports.map (·.operation) ++ ·) ih
  change within (Core.sample.key :: (a.linePorts.map (·.operation) ++
    ((a.hashes.map HashService.service).map Ideal.Recipe.install).flatMap (·.provides))) op =
      true at asked
  rw [provided] at asked
  simp only [within, List.contains_cons, List.contains_append, Bool.or_eq_true,
    List.contains_nil, Bool.or_false] at asked unpaid unhashed ⊢
  rcases asked with sample | line | hash
  · exact sample
  · exact absurd line unpaid
  · exact absurd hash unhashed

/-- The handler of the built player: an operation of the line's service asks the cell at its
input, an operation of a hash asks the primitive at its query, and a sample draws. -/
noncomputable def handler :
    QueryImpl a.PlayerSpec (StateT Unit (OracleComp a.Oracles)) :=
  ⟨fun op =>
    if paid : within (a.linePorts.map (·.operation)) op.val = true then
      let input := a.linePort.project ⟨op.val, paid⟩
      liftM (cast input.property <$>
        (liftM (a.Oracles.query (.inr input.val)) : OracleComp a.Oracles Seed))
    else if hashed : within (HashService.operations a.hashes) op.val = true then
      let asked := HashService.project a.hashes ⟨op.val, hashed⟩
      liftM (cast asked.property <$>
        (liftM (a.Oracles.query (.inl (.inr asked.val))) :
          OracleComp a.Oracles (a.prim.Range asked.val)))
    else
      liftM (liftComp ((a.sampling.samples.handler
        ⟨op.val, a.paid_or_sample op.val op.property paid hashed⟩).run' ()) a.Oracles)⟩

/-- The player that the entry builds: the given one with each operation answered by the handler,
giving what its submission reads as, with no value heard where the proof reads as none. -/
noncomputable def toPlayer {Claim Message B : Type} (read : B → Claim × Option (List Message))
    (player : Unit → OracleComp a.PlayerSpec B) :
    Unit → OracleComp a.Oracles (Claim × List Message × Unit) :=
  fun input => (fun submitted => ((read submitted).1, ((read submitted).2.getD []), ())) <$>
    translated a.handler () player input

/-- The budget that the built player keeps to: the cells at the charge of the line's hash, the
queries of each hash at its own charge, and nothing else. -/
def counts (budget : Budget) : Budget :=
  fun key => if key = cells then budget a.lineCharge
    else match a.hashes.find? (·.counted == key) with
      | some hash => budget hash.charge
      | none => 0

end ServiceTable

end Table


end Demonstrandum.Opening

/-! ## Splitting the joint cache at the first installed service -/

namespace Demonstrandum.Opening.HashService

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v}

/-- The services of a list of hashes, installed. -/
abbrev installed (hs : List (HashService I)) := (hs.map service).map Ideal.Recipe.install

/-- The answer of the primitive's random oracle at a query whose answer has the type of an
operation's reply, from a cache: the answer cast to that type, and the states of the services at
the cache that the oracle leaves. -/
noncomputable def answer (hs : List (HashService I)) (op : Operation I)
    (q : {i : Asked hs // (spec hs).Range i = El I.carrier op.reply})
    (cache : (spec hs).QueryCache) :
    ProbComp (El I.carrier op.reply × (Ideal.together (installed hs)).State) :=
  (fun z => (cast q.property z.1, states hs z.2)) <$>
    ((spec hs).randomOracle q.val).run cache

/-- The answer to an operation of one of the services, from a cache: `answer` at the query that
`project` gives of the operation. -/
noncomputable def ask (hs : List (HashService I)) (op : Operation I)
    (inside : within (operations hs) op = true) (cache : (spec hs).QueryCache) :=
  answer hs op (project hs ⟨op, inside⟩) cache

variable (h : HashService I) (rest : List (HashService I)) (op : Operation I)
    (inside : within (operations (h :: rest)) op = true)
    (c : (h.Input →ₒ h.Digest).QueryCache) (d : (spec rest).QueryCache)

/-- **An operation of the first hash is answered at its own cache**: at the joint cache of a cache
of the first hash and one of the rest, the answer to an operation of the first hash is the
handler of its installed service at its own cache, with the states of the rest at their cache. -/
theorem ask_first (own : within (h.ports.map (·.operation)) op = true) :
    ask (h :: rest) op inside (QueryCache.addEquiv (h.Input →ₒ h.Digest) (spec rest) (c, d)) =
      (fun z => (z.1, z.2, states rest d)) <$>
        (h.service.install.world.handler ⟨op, own⟩).run c := by
  unfold ask
  simp only [project]
  erw [dite_eq_left own]
  unfold answer
  erw [h.port.answer ⟨op, own⟩ c, LeftPrimitive.paired c d, Functor.map_map, Functor.map_map]
  rfl

/-- **An operation of a later hash is answered by the rest**: at the joint cache of a cache of the
first hash and one of the rest, the answer to an operation that is not of the first hash and is
of the rest is the answer of the rest at their cache, with the first hash's cache as it was. -/
theorem ask_later (skip : ¬ within (h.ports.map (·.operation)) op = true)
    (later : within (operations rest) op = true) :
    ask (h :: rest) op inside (QueryCache.addEquiv (h.Input →ₒ h.Digest) (spec rest) (c, d)) =
      (fun z => (z.1, c, z.2)) <$> ask rest op later d := by
  unfold ask
  simp only [project]
  erw [dite_eq_right skip]
  unfold answer
  erw [RightPrimitive.paired c d, Functor.map_map, Functor.map_map]
  rfl

end Demonstrandum.Opening.HashService

/-! ## A projected operation reaches its own port and preserves every other cache -/

namespace Demonstrandum.Opening.HashService

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v}

/-- **An operation is answered by the service that provides it**: for an operation of one of the
services there are a hash, the place of its installed service among the installed services and
the evidence that this service provides the operation, such that the answer from a cache is the
handler of that service at its part of the states of the cache, with the part that it leaves set
at that place and every other part as it was. -/
theorem served (hs : List (HashService I)) (op : Operation I)
    (inside : within (operations hs) op = true) (cache : (spec hs).QueryCache) :
    ∃ (h : HashService I) (ref : Ideal.Reference h.service.install (installed hs))
        (owns : within h.service.install.provides op = true),
      ask hs op inside cache =
        (fun z => (z.1, ref.set (states hs cache) z.2)) <$>
          (h.service.install.world.handler ⟨op, owns⟩).run (ref.get (states hs cache)) := by
  induction hs with
  | nil => exact absurd inside Bool.false_ne_true
  | cons head rest ih =>
    obtain ⟨⟨c, d⟩, rfl⟩ :=
      (QueryCache.addEquiv (head.Input →ₒ head.Digest) (spec rest)).surjective cache
    by_cases own : within (head.ports.map (·.operation)) op = true
    · exact ⟨head, .here _, own, ask_first head rest op inside c d own⟩
    · have either : (head.ports.map (·.operation) ++ operations rest).contains
          op.declaration.key = true := inside
      rw [List.contains_append, Bool.or_eq_true] at either
      have later : within (operations rest) op = true := either.resolve_left own
      obtain ⟨h, ref, owns, step⟩ := ih later d
      refine ⟨h, .there _ ref, owns, ?_⟩
      erw [ask_later head rest op inside c d own later, step, Functor.map_map]
      rfl

end Demonstrandum.Opening.HashService

/-! ## The service responsible for each counted class -/

namespace Demonstrandum.Opening.HashService

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v}

/-- **Each counted class has a hash responsible for it**: a hash of the list whose counted key is
the class's key, such that an operation whose projected query the class counts is an operation of
that hash's ports. -/
theorem responsible (hs : List (HashService I))
    (e : Key × (Asked hs → Bool)) (mem : e ∈ classes hs) :
    ∃ h ∈ hs, e.1 = h.counted ∧
      ∀ (op : Operation I) (yes : within (operations hs) op = true),
        e.2 (project hs ⟨op,yes⟩).val = true → within (h.ports.map (·.operation)) op = true := by
  induction hs with
  | nil => cases mem
  | cons h hs ih =>
    rw [classes, List.mem_cons] at mem
    rcases mem with rfl | mem
    · refine ⟨h, List.mem_cons_self, rfl, ?_⟩
      intro op yes counted
      rw [project] at counted
      split at counted
      · assumption
      · cases counted
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp mem
      obtain ⟨k, hk, eq, r⟩ := ih d hd
      refine ⟨k, List.mem_cons_of_mem _ hk, eq, ?_⟩
      intro op yes counted
      rw [project] at counted
      split at counted
      · cases counted
      · exact r op _ counted

/-- Where the counted keys of a list of hashes are distinct, the hash found at the counted key of a
member is that member. -/
theorem unique (hs : List (HashService I)) (distinct : (hs.map (·.counted)).Nodup)
    (h : HashService I) (mem : h ∈ hs) :
    hs.find? (·.counted == h.counted) = some h := by
  induction hs with
  | nil => cases mem
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [List.find?_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · have different : a.counted ≠ h.counted := by
        intro he
        exact distinct.1 (he ▸ List.mem_map_of_mem mem)
      simpa [beq_eq_false_iff_ne.mpr different] using ih distinct.2 mem

/-- **The hash of a counted class**, where the cells and the counted keys are all distinct: the
key of each counted class is not the cells, and the class has a hash of the list that is the hash
found at its key and such that an operation whose projected query the class counts is an
operation of that hash's ports. -/
theorem service_counted (hs : List (HashService I)) (apart : (cells :: hs.map (·.counted)).Nodup)
    (e : Key × (Asked hs → Bool)) (mem : e ∈ classes hs) :
    ∃ h ∈ hs, e.1 ≠ cells ∧ hs.find? (·.counted == e.1) = some h ∧
      ∀ (op : Operation I) (yes : within (operations hs) op = true),
        e.2 (project hs ⟨op,yes⟩).val = true → within (h.ports.map (·.operation)) op = true := by
  obtain ⟨h, member, charge, pays⟩ := responsible hs e mem
  obtain ⟨outside, distinct⟩ := List.nodup_cons.mp apart
  exact ⟨h, member, fun eq => outside (eq ▸ charge.symm ▸ List.mem_map_of_mem member),
    charge.symm ▸ unique hs distinct h member, pays⟩

end Demonstrandum.Opening.HashService

end
