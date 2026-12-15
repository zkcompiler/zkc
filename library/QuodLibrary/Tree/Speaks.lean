module

public import QuodLibrary.Tree.Compiled
public import Demonstrandum.Bridge.Speaker
public import Demonstrandum.Theory.Provider.Complete

/-!
# The law of the prover's code at the tree provider

The prover that the tree's reader gives runs the speaking group's program under a commitment
that hashes each vector said and says its root through the line, then the stage's decision on the
transcript that the program gives under a record of the positions asked, then the openings of
each handle made (`proverSpeaking`). In the theory, the prover of the interaction compiled by the
tree provider at chunks (`Provider.speaker`) is a prover at leaf payloads, a record's prover at
the ideal interaction, with each payload said as its commitment and the openings of the theory's
prover after the stage (`Provider.compile_spoken_passes`).

**The speaking group at names** (`namesSpeaker`). The program, run against a chooser of coins,
says the chunk of each value that it says, and of each vector that it says through the kind's
`send` the leaves that the commitment hashes (`vectorLeaves`: the item's bytes at each position,
the last item past the length), replying the handle that the count of the oracle messages said
names, as the commitment and the hearing at names name it. The tie to a record's prover
(`TreeSpeaksAs`) is its own notion, and not a positional reading of the hearing read the other
way: a reading relates what two hearings hear, while the prover is a program that says, and the
code runs the decision on the transcript that the program gives, which no reading of paths sees.
So the tie says that wherever the hearing at leaf payloads ends with the record's prover against
a chooser, the program ends having said that path and gives that transcript first; the tests show
a program that says the same path and gives another handle, which the code's verifier rejects
where the compiled interaction accepts. The tie is the line's tie (`SpeaksAs`) with the kind's
`send` heard as an oracle message and the transcript given pinned.

**The line's chooser** (`treeChoose`). At a path of the compiled interaction, the coin is the
draw of the seed of the cell of the chunks said along it, a commitment's chunk being the format
of its digest, at the index of the coin in its block. The opening phase draws no coin, so the
chunks of openings are never read by a draw.

**The law** (`TreeProverLaw`). At a related tagged claim and witness and a prover at leaf payloads
that the speaking group's program is tied to, every outcome of the honest run of the prover and
the verifier in hand from every pair of caches leaves a later pair of caches. At every table of
seeds and function of the tree's hash agreeing with them, where the compiled prover ends the
compiled interaction against the line's chooser with a path, the cells of the line that the later
cache holds and the first did not are cells of the chunks before a coin of that path that starts a
block, and the outcome accepts where the line's slots draw every coin of that path and the
compiled interaction accepts its end. The goals of completeness take that much: with no error,
where every slot draws every coin (`tree_never`), the compiled prover being accepted wherever the
record's prover passes the ideal interaction (`Provider.compile_spoken_passes`). What the law
says of the cells of the line is for the goal where a slot can miss a coin, a rejected outcome
leaving a missing seed and at most a cell of the line for each block; that goal is not stated
yet, so no theorem reads that part. The tests run the prover and the verifier with the line's cache
kept: a miss in the first of two blocks leaves the one cell of that block, holding the missing
seed; a miss in the second leaves the two; an accepted run's verifier adds no cell; and from a
cache that holds the cell already the run adds none.

The attacks that the tests run on it, each evaluated at fixed functions: a speaking group that
makes its handle through a package of its own has no proof and is tied to no prover that the
hearing ends with; a hearer that makes its handle itself agrees with the compiled interaction,
both accepting where the decision asks nothing and both failing where it asks; a decision that
makes a handle names the handle committed below the count, both accepting, and none past it, both
failing; a decision that provides the kind's query itself is accepted on both sides; a speaking
group that gives another transcript than the hearing's is rejected by the code and excluded by the
tie; two commitments at a reader of one handle give no proof while the compiled interaction
accepts, which the condition on the commitments heard excludes. So the law takes no condition on
the origin of handles.

SKELETON: the law at the prover and the verifier that the reader gives is a hole (`tree.prover`).
It is stated where the two services are as in the law of the tree's code, the verifier is checked
and cannot stop, the speaking group takes the claim and one witness, the stage's interaction at
names hears at most as many commitments as the code keeps handles, the formats at the profile
accept nothing but what they write and the format of an item reads back what it writes. What the
hole owes is in its marker: the speaking group's run under the commitment with the cells of the
line that it asks, the decision's run under the record with the openings said, and the verifier's
run.
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum OracleSpec OracleComp

@[expose] public section

/-! ## The speaking group at names -/

section Speaker

variable {v : Vocabulary} (I : Interpretation v)

/-- The payload of a label at the tree provider at chunks: the leaves of its tree. -/
abbrev TreePayload (profile : Nat) : OracleLabel → Type :=
  fun label => Fin (2 ^ (treeLayout I profile).depth label) → ByteArray

/-- A path of the interaction at names with the leaves of each oracle message for its handle. -/
abbrev LeafPath (profile : Nat) :=
  Path (Heard (List UInt8) OracleLabel (Provider.Unsalted (TreePayload I profile)))
    (CoinTypeOf v) (CoinOf I)

/-- The item of a vector at a position, in its universal form. -/
def itemOf (vector : Val I.carrier) (position : Nat) : Val I.carrier :=
  match vector with
  | .sequence items => items.getD position (.tuple [])
  | _ => .tuple []

/-- **The leaves of a vector**, as the commitment hashes them: at each position of the tree, the
bytes of the item at that position, the item at the last position past the length. -/
def vectorLeaves (profile length : Nat) (label : OracleLabel) (vector : Val I.carrier) :
    TreePayload I profile label :=
  fun position =>
    ⟨(writeUniversal I.formats profile (itemOf I vector (min position.val (length - 1)))).toArray⟩

/-- The count of the oracle messages said along a path. -/
def handlesSaid {Plain Label CoinType : Type} {Handle : Label → Type} {Coin : CoinType → Type}
    (path : Path (Heard Plain Label Handle) CoinType Coin) : Nat :=
  (Heard.handles (Path.messages path)).length

/-- **The speaking group at names** against a chooser of coins, a handler of its operations in
the program's monad: `send` appends the chunk of the value said, as heard; `getCoin` hears the
coin that the chooser gives at the path so far and appends it, as drawn; the kind's `send` at a
label appends the leaves of the vector said as the oracle message of the label, and replies the
handle of the label that the count of the oracle messages said before names, as the commitment
of the provider names it; every other operation and every end is passed on. Its state is the
path. -/
def namesSpeaker (profile length : Nat) (label : OracleLabel)
    (choose : LeafPath I profile → (type : CoinTypeOf v) → CoinOf I type) :
    QueryImpl (signature I) (StateT (LeafPath I profile) (Process I)) :=
  ⟨fun
    | .inl operation => StateT.mk fun path =>
      if operation.declaration.key = Core.send.key then
        match sentValue I operation, decode I.carrier operation.reply (.tuple []) with
        | some value, some reply =>
          pure (reply, path ++ [.heard (.plain (writeUniversal I.formats profile value))])
        | _, _ => exit .fault
      else if operation.declaration.key = Core.getCoin.key then
        if coin : GroundTy.isCoin v.coinType operation.reply = true then
          pure (choose path ⟨operation.reply, coin⟩,
            path ++ [.coin ⟨operation.reply, coin⟩ (choose path ⟨operation.reply, coin⟩)])
        else exit .reject
      else if operation.declaration.key = .ofKind label.kind .send then
        match sentValue I operation, decode I.carrier operation.reply
            (.handle label.kind label.naturals label.types (handlesSaid path)) with
        | some value, some reply =>
          pure (reply, path ++ [.heard (.oracle label ((), vectorLeaves I profile length label value))])
        | _, _ => exit .fault
      else (·, path) <$> perform operation
    | .inr which => liftM (liftM ((signature I).query (.inr which)) :
        Process I (control.Range which))⟩

/-- **The tie of a speaking group's program to the prover of a record of completeness at names**:
against every chooser of coins, wherever the hearing at leaf payloads run with the record's prover
ends, the program run by the speaking group at names ends having said that run's path, with a
result whose first item is the transcript at which the hearing ends. -/
def TreeSpeaksAs (profile length : Nat) (label : OracleLabel) (speaking : Process I (Val I.carrier))
    {Handles : Type}
    (hearing : Hearing (Heard (List UInt8) OracleLabel (Provider.Unsalted (TreePayload I profile)))
      (CoinTypeOf v) (CoinOf I) (Val I.carrier × Handles))
    (speak : LeafPath I profile →
      Option (Heard (List UInt8) OracleLabel (Provider.Unsalted (TreePayload I profile)))) :
    Prop :=
  ∀ (choose : LeafPath I profile → (type : CoinTypeOf v) → CoinOf I type) path transcript,
    hearing.spokenPath speak choose [] = some (path, transcript) →
      ∃ rest, (simulateQ (namesSpeaker I profile length label choose) speaking).run [] =
        pure (.tuple (transcript.1 :: rest), path)

end Speaker

/-! ## The line's chooser on the compiled interaction -/

section Chooser

variable {v : Vocabulary} (I : Interpretation v)

/-- A path of the compiled interaction of the tree provider at chunks. -/
abbrev CompiledPath (width : Nat) :=
  Path (Heard (List UInt8) OracleLabel fun _ => Digest width) (CoinTypeOf v) (CoinOf I)

/-- The chunk that the code says for a message of the compiled interaction: a plain chunk as
itself, and a commitment as the format of its digest at the profile, as the commitment says its
root through the line. -/
def compiledChunk (profile width : Nat) :
    Heard (List UInt8) OracleLabel (fun _ => Digest width) → List UInt8
  | .plain chunk => chunk
  | .oracle _ digest => writeValue I.formats profile (digestType width) (digestValue I width digest)

/-- The chunks of the messages along a path of the compiled interaction. -/
def compiledChunks (profile width : Nat) (path : CompiledPath I width) : List (List UInt8) :=
  (Path.messages path).map (compiledChunk I profile width)

/-- **The line's chooser on paths of the compiled interaction**: at a path, the draw of the seed
of the cell of the chunks said along it, at the index of the coin in its block, or the other
chooser's coin where the draw misses. The opening phase draws no coin, so only the chunks of
the stage's part are ever read. -/
def treeChoose {Seed : Type} (profile width : Nat)
    (draw : Nat → (type : CoinTypeOf v) → Seed → Option (CoinOf I type))
    (seeds : List (List UInt8) → Seed)
    (otherwise : CompiledPath I width → (type : CoinTypeOf v) → CoinOf I type) :
    CompiledPath I width → (type : CoinTypeOf v) → CoinOf I type :=
  fun before type =>
    (draw (Path.coinsSince before) type (seeds (compiledChunks I profile width before))).getD
      (otherwise before type)

end Chooser

/-! ## The law of the prover's code -/

section Law

variable {v : Vocabulary} {width lineWidth lineCapacity : Nat}
  (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) (Asked width)
    (Digest width))

/-- The hearing at leaf payloads of the stage at a tagged claim: the ideal interaction's, at which
a record of completeness is stated. -/
noncomputable abbrev leafHearing (profile : Nat) (hearer decision : Resolved)
    (naturals : List Nat) (claim : GroundTy)
    (tagged : List UInt8 × El a.library.interpretation.carrier claim) :=
  (NamedInteraction.ideal (taggedNames a profile hearer decision naturals claim) (fun _ => Unit)
    (treeProvider a.library.interpretation profile width).read).hearing tagged

/-- The draw of the line's slots at a seed. -/
abbrev slotsDraw :=
  slotDraw (Fin lineWidth → Fin 256) lineCapacity (slotCoin a.library.interpretation lineWidth)

/-- The interaction compiled by the tree provider at the stage at tagged claims. -/
noncomputable abbrev treeCompiled (profile : Nat) (label : OracleLabel) (openings : Nat)
    (hearer decision : Resolved) (naturals : List Nat) (claim : GroundTy) :=
  (treeProvider a.library.interpretation profile width).compile (openingsAt label openings)
    (taggedNames a profile hearer decision naturals claim)

/-- **The law of the prover's code at the tree provider**: at a related tagged claim and witness,
wherever the speaking group's program is tied to a prover at leaf payloads (`TreeSpeaksAs`),
every outcome of the honest run of the prover in hand and then the verifier in hand, from every
pair of caches of the line's hash and the tree's, leaves the state of a later pair of caches; and
at every table of seeds and function of the tree's hash that agree with them, where the compiled
prover of that prover, against the line's chooser (`treeChoose`) at the cells of the line at the
root, ends the compiled interaction with a path, every cell of the line that the later cache holds
and the first did not is the cell of the chunks before a coin of that path that starts a block,
and the outcome accepts where the line's slots draw every coin of that path and the compiled
interaction accepts its end. -/
structure TreeProverLaw [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (root : ByteArray) (profile : Nat) (label : OracleLabel) (length openings roles : Nat)
    (hearer decision speaker verify prove : Resolved) (naturals : List Nat)
    (claim witness : GroundTy) : Prop where
  runs : ∀ (submitted : ElAll a.model.interpretation.carrier [.bytes, claim, witness])
      (speak : LeafPath a.library.interpretation profile →
        Option (Heard (List UInt8) OracleLabel
          (Provider.Unsalted (TreePayload a.library.interpretation profile)))),
    TreeSpeaksAs a.library.interpretation profile length label
      (meaning a.library.interpretation speaker (naturals ++ List.range roles)
        [encode a.library.interpretation.carrier claim submitted.2.1,
          encode a.library.interpretation.carrier witness submitted.2.2.1])
      (leafHearing a profile hearer decision naturals claim (submitted.1.data.toList, submitted.2.1))
      speak →
    ∀ (lineCache : (ByteArray →ₒ QuodLibrary.Transport.Seed lineWidth lineCapacity).QueryCache)
      (hashCache : (Asked width →ₒ Digest width).QueryCache),
    ∀ ended ∈ support ((a.model.honest verify prove naturals .bytes
        [encode a.model.interpretation.carrier .bytes submitted.1,
          encode a.model.interpretation.carrier claim submitted.2.1]
        (encode a.model.interpretation.carrier witness submitted.2.2.1)).run
          (a.state lineCache hashCache)),
      ∃ lastLine lastHash, ended.2 = a.state lastLine lastHash ∧
        ∀ (seeds : ByteArray → QuodLibrary.Transport.Seed lineWidth lineCapacity)
          (answers : QueryImpl (TreeHash ByteArray (Digest width)) Id)
          (otherwise : CompiledPath a.library.interpretation width → (type : CoinTypeOf v) →
            CoinOf a.library.interpretation type),
          (∀ cell seed, lastLine cell = some seed → seeds cell = seed) →
          (∀ asked digest, lastHash asked = some digest → answers asked = digest) →
          ∀ path transcript,
            ((treeCompiled a profile label openings hearer decision naturals claim).hearing
                (submitted.1.data.toList, submitted.2.1)).spokenPath
              ((treeProvider a.library.interpretation profile width).speaker answers
                (openingsAt label openings) (taggedNames a profile hearer decision naturals claim)
                speak (submitted.1.data.toList, submitted.2.1))
              (treeChoose a.library.interpretation profile width (slotsDraw a)
                (fun chunks => seeds (taggedLine a.library.interpretation root profile naturals
                  claim ((submitted.1.data.toList, submitted.2.1), chunks))) otherwise) [] =
              some (path, transcript) →
            (∀ cell, lastLine cell ≠ none → lineCache cell = none →
              ∃ before type value rest, path = before ++ .coin type value :: rest ∧
                Path.coinsSince before = 0 ∧
                cell = taggedLine a.library.interpretation root profile naturals claim
                  ((submitted.1.data.toList, submitted.2.1),
                    compiledChunks a.library.interpretation profile width before)) ∧
            ((∀ before type value rest, path = before ++ .coin type value :: rest →
                (slotsDraw a (Path.coinsSince before) type
                  (seeds (taggedLine a.library.interpretation root profile naturals claim
                    ((submitted.1.data.toList, submitted.2.1),
                      compiledChunks a.library.interpretation profile width before)))).isSome) →
              (∃ output, ((treeCompiled a profile label openings hearer decision naturals
                claim).answered answers).accepts (submitted.1.data.toList, submitted.2.1)
                  transcript output) →
              ended.1 = true)

end Law

end

public section

variable {v : Vocabulary} {width lineWidth lineCapacity : Nat}

set_option warn.sorry false in
/-- **The law of the prover's code at the prover and the verifier that the reader gives.** At a
view of an assembly whose first service is the line's hash at the deployment's sizes, supplied by
the line's unit, and whose second is the tree's hash, installed; at a kind of fixed vectors of an
item and a length; where the tree's reader gives a verifier of the stage's hearer and decision
that is checked and cannot stop, and a prover of them and a speaking group that takes the claim
and a witness, at naturals of the stage's count, its claim's type and the witness's type; where
the stage's interaction at names hears at most as many commitments as the commitment and the
receipt keep handles; where the formats at the profile accept nothing but what they write; and
where the format of an item at the profile reads back what it writes: the prover and the verifier
in hand obey the law of the prover's code, at the root of the verifier's line, the kind's label,
its length and openings, and the stage's roles.

The law takes no condition on the origin of handles. A speaking group or a hearer that makes its
handle itself, and a decision that makes a handle or provides the kind's query itself, are either
outside the tie to a prover at leaf payloads, or the code and the compiled interaction agree on
them: the tests carry each case, evaluated.

HOLE(tree.prover): three parts, at a function of the tree's hash and a table of seeds that agree
with the later caches.

The speaking group's run: the run of the prover in hand (`proverSpeaking` under the line's
sender) at a tagged claim and witness, from the state of two caches, is the speaking group's
program run against the line's chooser at the cells of the line at the root, with the kind's
`send` answered by the commitment (`commitPackage`): from the tie (`TreeSpeaksAs`), it says the
chunk of each value said and the digest of the root of the leaves of each vector said
(`vectorLeaves`), which the compiled prover says at a function of the tree's hash that agrees with
the cache (`Provider.speaker`, `Provider.commitHandle`), names each handle by the count, as the
hearing at names does, and gives the transcript at which the hearing at leaf payloads ends, at
most `handles` commitments being said by the condition on the hearing; it asks the line's hash
only at the first coin of a block, at the cell of the chunks said before it, and ends at the first
coin that the slots do not draw.

The decision's run under the record: on that transcript, the decision under the record
(`recordPackage`) asks the kind's query at the handles that the transcript names and answers each
from the vector kept, as the compiled prover's queries (`Provider.askedAt`) read the payload; the
positions recorded at a root are the first `openings` positions asked of it, and the openings said
are those of the theory's prover (`Provider.respond`, `openedPositions`) written as the code
writes them, which the verifier reads back as the theory's openings, as in the law of the tree's
code (`readOpening`), the item's format reading back what it writes.

The verifier's run: the hearing under the receipt hears what the prover said, draws the same
coins at the same cells of the line, so it asks no cell that the prover did not, and its verdict
accepts where the compiled decision accepts at the function of the tree's hash that agrees with
the second cache: the comparison of the law of the tree's code (`tree.law`, its part from the
tree's checks against the compiled decision) read the other way, at a transcript that reads
back. -/
theorem treeProverLaw
    (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity)
      (Asked width) (Digest width))
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (valid : a.assembly.valid = true)
    (lineFound : v.operationInScope? (QuodLibrary.Transport.hash lineWidth lineCapacity).key =
      some (QuodLibrary.Transport.hash lineWidth lineCapacity))
    (lineServed : a.lineService = Ideal.Recipe.oracle a.lineName a.lineCharge
      [QuodLibrary.Transport.port lineWidth lineCapacity]
      (QuodLibrary.Transport.linePort a.library.interpretation lineFound))
    (lineSupplied : QuodLibrary.Transport.entry a.library.carrier lineWidth lineCapacity ∈
      a.library.units)
    (installed : TreeInstallation a.library.interpretation width)
    (leafFound : v.operationInScope? (leafHash width).key = some (leafHash width))
    (nodeFound : v.operationInScope? (nodeHash width).key = some (nodeHash width))
    (served : a.hashService =
      oracle a.library.interpretation leafFound nodeFound a.hashName a.hashCharge)
    (purpose : List UInt8) (profile handles openings : Nat)
    (signature : DescriptionSignature) (hearer decision speaker : Resolved) (kind : KindDecl)
    (item : Ty) (length : Nat) (shaped : vectorKind? kind = some (item, length))
    (verify prove : Resolved)
    (inHand : providerInHand purpose profile lineWidth lineCapacity width handles openings
      signature hearer decision kind item length = some verify)
    (proved : proverInHand purpose profile lineWidth lineCapacity width handles openings
      signature hearer decision speaker kind item length = some prove)
    (checked : verify.checked v = true) (stops : verify.stopFree = true)
    (naturals : List Nat) (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : signature.claim.eval naturals [] [] = claim)
    {claimSlot witnessType : Ty}
    (spoken : speaker.signature.parameters = [claimSlot, witnessType]) (witness : GroundTy)
    (witnessed : witnessType.eval (naturals ++ List.range signature.roles.length) [] [] = witness)
    (bounded : ∀ stated, ((namesOf a.library.interpretation profile hearer decision naturals
      claim).hearing stated).HandlesAtMost handles)
    (canonical : a.library.interpretation.formats.canonical profile)
    (readsItems : ∀ value, readValue a.library.interpretation.formats profile (item.eval [] [] [])
      (writeValue a.library.interpretation.formats profile (item.eval [] [] []) value) =
        some (value, [])) :
    TreeProverLaw a (providerRoot purpose profile lineWidth lineCapacity width handles openings
        signature hearer decision kind item length)
      profile ⟨kind.key, [], []⟩ length openings signature.roles.length hearer decision speaker
      verify prove naturals claim witness := sorry

end

end QuodLibrary.Tree
