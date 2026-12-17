module

public import QuodLibrary.Tree.Compiled
public import Demonstrandum.Bridge.Speaker
public import Demonstrandum.Theory.Provider.Complete
import Demonstrandum.Semantics.Format
import Demonstrandum.Semantics.Types.Size
import Quod.Bytes.Natural.Laws

/-!
# The law of the prover's code at the tree provider

The prover that the tree's reader gives runs the speaking group's program under a commitment
that hashes each vector said and says its root through the line, then the stage's decision on the
transcript that the program gives under a record of the positions asked, then the openings of
each handle made (`proverSpeaking`). In the theory, the prover of the interaction compiled by the
tree provider at chunks (`Provider.speaking`) is a prover at leaf payloads, a program at the
wire that returns the view, under the handler that commits each payload said, and then the
theory's prover of the opening phase at the queries that the decision asks at the view returned
(`Provider.speaking_ends`).

**The speaking group at names** (`namesSpeaking`). The program is read at the wire of the
interaction at names with leaf payloads (`classifyNames`): a `send` says the chunk of its value;
a `getCoin` awaits the coin of its type; the kind's `send` at the label says the leaves that the
commitment hashes (`vectorLeaves`: the item's bytes at each position, the last item past the
length) as the oracle message of the label, and replies the handle that the count of the oracle
messages said before names, as the commitment and the hearing at names name it; every other
operation and every end is the speaker's own. The program gives a result whose first item is
the transcript, so the prover of the theory is the program at the wire with the first item of
its result returned (`givenView`). No reading of paths sees the transcript that a program gives,
and the code runs the decision on it: the tests show a program that says the same path as
another and gives another handle, which the code's verifier rejects. So the law takes a
condition on what the program gives (below), and the compiled prover opens the queries of the
view returned, as the code does.

**The line's chooser** (`treeChoose`). At a path of the compiled interaction, the coin is the
draw of the seed of the cell of the chunks said along it, a commitment's chunk being the format
of its digest, at the index of the coin in its block. The opening phase draws no coin, so the
chunks of openings are never read by a draw.

**The law** (`TreeProverLaw`). At a tagged claim and witness, where the speaking group's
program at the wire gives first the transcript at which the hearing at leaf payloads ends,
whenever it returns against a chooser of coins with a path along which that hearing ends, every
outcome of the honest run of the prover and the verifier in hand from every pair of caches
leaves a later pair of caches. At every table of seeds and function of the tree's hash agreeing
with them, where the compiled prover of the program returns against the line's chooser with a
path along which the compiled interaction ends, the cells of the line that the later cache holds
and the first did not are cells of the chunks before a coin of that path that starts a block,
and the outcome accepts where the line's slots draw every coin of that path and the compiled
interaction accepts its end. The goals of completeness take that much: with no error, where
every slot draws every coin (`tree_never`), the compiled prover being accepted wherever the
program at the wire passes the hearing at leaf payloads at a transcript that compiles
(`Provider.speaking_ends`). What the law says of the cells of the line is read by no goal: it
says where a run draws each seed, one cell of the line for each block, which is what a
simulator that programs the hash and a player that is run again from one cell are stated with.
The tests run the prover and the verifier with the line's cache kept: a run of one block leaves
the one cell and a run of two blocks the two; the verifier of an accepted run adds no cell; and
from a cache that holds the cell already the run adds none.

The attacks that the tests run on it, each evaluated at fixed functions on the code's side and
on the compiled side: a speaking group that makes its handle through a package of its own has no
proof, and its compiled prover says no commitment, so the compiled interaction does not end; a
hearer that makes its handle itself agrees with the compiled interaction, both accepting where
the decision asks nothing and both failing where it asks; a decision that makes a handle names
the handle committed below the count, both accepting, and none past it, both failing; a decision
that provides the kind's query itself is accepted on both sides; a speaking group that gives
another transcript than the hearing's is rejected by the code, and is outside the condition on
what the program gives; two commitments at a reader of one handle give no proof while the
compiled interaction accepts, which the condition on the commitments heard excludes. So the law
takes no condition on the origin of handles.

SKELETON: the law at the prover and the verifier that the reader gives is a hole (`tree.prover`).
It is stated where the two services are as in the law of the tree's code, the verifier is checked
and cannot stop, the speaking group takes the claim and one witness, the stage's interaction at
names hears at most as many commitments as the code keeps handles, the formats at the profile
accept nothing but what they write, the format of an item reads back what it writes, and the
chunk of an opening, as the prover's code writes it, reads back what it writes. The last is a
condition of its own: in the chunk the item stands before the digests of the siblings, and a
format of the item that reads back only where nothing follows meets every other condition while
the honest run refuses (the tests carry it); a format of the item that reads back before any
bytes gives it (`opened_readsBack`). The conditions exclude that failure; that they suffice is
what the hole owes. What the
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

/-- A speaker at names with the leaves of each oracle message for its handle: its own operations
are the operations and the ends of the vocabulary. -/
abbrev LeafSpeaking (profile : Nat) (α : Type) : Type :=
  Speaking (signature I)
    (Heard (List UInt8) OracleLabel (Provider.Unsalted (TreePayload I profile))) (CoinOf I) α

/-- **The wire at names read off a program of the speaking group**, a handler of its operations
whose state is the count of the oracle messages said: `send` says the chunk of the value said;
`getCoin` awaits the coin of its type; the kind's `send` at a label says the leaves of the
vector said as the oracle message of the label, and replies the handle of the label that the
count names, as the commitment of the provider names it; every other operation and every end is
the speaker's own. -/
def classifyNames (profile length : Nat) (label : OracleLabel) :
    QueryImpl (signature I) (StateT Nat (LeafSpeaking I profile)) :=
  ⟨fun
    | .inl operation => StateT.mk fun count =>
      if operation.declaration.key = Core.send.key then
        match sentValue I operation, decode I.carrier operation.reply (.tuple []) with
        | some value, some reply =>
          Speaking.say (.plain (writeUniversal I.formats profile value)) >>= fun _ =>
            pure (reply, count)
        | _, _ => leave I .fault
      else if operation.declaration.key = Core.getCoin.key then
        if coin : GroundTy.isCoin v.coinType operation.reply = true then
          Speaking.await (⟨operation.reply, coin⟩ : CoinTypeOf v) >>= fun value =>
            pure (value, count)
        else leave I .reject
      else if operation.declaration.key = .ofKind label.kind .send then
        match sentValue I operation, decode I.carrier operation.reply
            (.handle label.kind label.naturals label.types count) with
        | some value, some reply =>
          Speaking.say (.oracle label ((), vectorLeaves I profile length label value)) >>=
            fun _ => pure (reply, count + 1)
        | _, _ => leave I .fault
      else (liftM ((wireSpec (Heard (List UInt8) OracleLabel
          (Provider.Unsalted (TreePayload I profile))) (CoinOf I) + signature I).query
            (.inr (.inl operation))) : LeafSpeaking I profile _) >>= fun value =>
        pure (value, count)
    | .inr which => StateT.mk fun _ => leave I which⟩

/-- **The speaking group at names**: its program read at the wire, from no oracle message
said. -/
def namesSpeaking (profile length : Nat) (label : OracleLabel)
    (speaking : Process I (Val I.carrier)) : LeafSpeaking I profile (Val I.carrier) :=
  (fun out => out.1) <$> (simulateQ (classifyNames I profile length label) speaking).run 0

/-- The view that a result of the speaking group gives: its first item. -/
def givenView : Val I.carrier → Val I.carrier
  | .tuple (first :: _) => first
  | other => other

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

/-- The hearing at leaf payloads of the stage at a tagged claim: the ideal interaction's, against
which the bound of the speaking group's program is stated. -/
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

/-- **The law of the prover's code at the tree provider**: at a tagged claim and witness, where
the speaking group's program at the wire (`namesSpeaking`), whenever it returns against a
chooser of coins with a path along which the hearing at leaf payloads ends, gives first the
transcript at which it ends, every outcome of the honest run of the prover in hand and then the
verifier in hand, from every pair of caches of the line's hash and the tree's, leaves the state
of a later pair of caches; and at every table of seeds and function of the tree's hash that
agree with them, where the program at leaf payloads, against the line's chooser (`treeChoose`)
through the commitments at that function, ends the interaction at payloads at a transcript that
compiles at that function (`Provider.Compiles`: among its conditions, the payloads committed
have distinct handles there), and the compiled prover of the program (`Provider.speaking`),
against the line's chooser at the cells of the line at the root, returns with a path along
which the compiled interaction ends, every cell of the line that the later cache holds and the
first did not is the cell of the chunks before a coin of that path that starts a block, and the
outcome accepts where the line's slots draw every coin of that path and the compiled interaction
accepts its end. -/
structure TreeProverLaw [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (root : ByteArray) (profile : Nat) (label : OracleLabel) (length openings roles : Nat)
    (hearer decision speaker verify prove : Resolved) (naturals : List Nat)
    (claim witness : GroundTy) : Prop where
  runs : ∀ (submitted : ElAll a.model.interpretation.carrier [.bytes, claim, witness]),
    (∀ (choose : LeafPath a.library.interpretation profile → (type : CoinTypeOf v) →
        CoinOf a.library.interpretation type) result path transcript,
      Speaking.said (m := Option) ⟨fun _ => none⟩ (fun before type => some (choose before type))
        (namesSpeaking a.library.interpretation profile length label
          (meaning a.library.interpretation speaker (naturals ++ List.range roles)
            [encode a.library.interpretation.carrier claim submitted.2.1,
              encode a.library.interpretation.carrier witness submitted.2.2.1])) [] =
        some (result, path) →
      (leafHearing a profile hearer decision naturals claim
        (submitted.1.data.toList, submitted.2.1)).advance path = some (.done transcript) →
      ∃ rest, result = .tuple (transcript.1 :: rest)) →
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
          Ends ((NamedInteraction.over (taggedNames a profile hearer decision naturals claim)
              (Provider.Unsalted (TreePayload a.library.interpretation profile))).hearing
                (submitted.1.data.toList, submitted.2.1))
            ((treeProvider a.library.interpretation profile width).Compiles answers
              (openingsAt label openings) (taggedNames a profile hearer decision naturals claim)
              (submitted.1.data.toList, submitted.2.1))
            (Speaking.said (m := Option) ⟨fun _ => none⟩
              (fun path type => some (treeChoose a.library.interpretation profile width
                (slotsDraw a) (fun chunks => seeds (taggedLine a.library.interpretation root
                  profile naturals claim ((submitted.1.data.toList, submitted.2.1), chunks)))
                otherwise (Path.mapHeard (Heard.mapHandle
                  ((treeProvider a.library.interpretation profile width).commitHandle answers))
                  path) type))
              (givenView a.library.interpretation <$>
                namesSpeaking a.library.interpretation profile length label
                  (meaning a.library.interpretation speaker (naturals ++ List.range roles)
                    [encode a.library.interpretation.carrier claim submitted.2.1,
                      encode a.library.interpretation.carrier witness submitted.2.2.1])) []) →
          ∀ path transcript,
            Speaking.said (m := Option)
                ((⟨fun _ => none⟩ : QueryImpl (signature a.library.interpretation) Option) +
                  answering answers)
              (fun before type => some (treeChoose a.library.interpretation profile width
                (slotsDraw a) (fun chunks => seeds (taggedLine a.library.interpretation root
                  profile naturals claim ((submitted.1.data.toList, submitted.2.1), chunks)))
                otherwise before type))
              ((treeProvider a.library.interpretation profile width).speaking
                (openingsAt label openings) (taggedNames a profile hearer decision naturals claim)
                (givenView a.library.interpretation <$>
                  namesSpeaking a.library.interpretation profile length label
                    (meaning a.library.interpretation speaker (naturals ++ List.range roles)
                      [encode a.library.interpretation.carrier claim submitted.2.1,
                        encode a.library.interpretation.carrier witness submitted.2.2.1]))
                (submitted.1.data.toList, submitted.2.1)) [] = some ((), path) →
            ((treeCompiled a profile label openings hearer decision naturals claim).hearing
                (submitted.1.data.toList, submitted.2.1)).advance path = some (.done transcript) →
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

/-! ## The chunk of an opening -/

/-- A sequence is read back from its bytes, followed by any bytes, where each of its items
is. -/
theorem sequence_readsBefore {carrier : Carriers} (formats : Formats carrier) (profile : Nat)
    {length : Nat} {item : Fin length → GroundTy}
    (each : ∀ position (value : El carrier (item position)) (rest : List UInt8),
      readValue formats profile (item position)
        (writeValue formats profile (item position) value ++ rest) = some (value, rest)) :
    ∀ (value : El carrier (.sequence length item)) (rest : List UInt8),
      readValue formats profile (.sequence length item)
        (writeValue formats profile (.sequence length item) value ++ rest) =
          some (value, rest) := by
  intro value rest
  let written := List.ofFn fun position =>
    writeValue formats profile (item position) (value position)
  have whole := collect_reads (fun position => readValue formats profile (item position))
    value (fun index => (written.drop index).flatten ++ rest) (fun position => by
      have split : written.drop position.val =
          writeValue formats profile (item position) (value position) ::
            written.drop (position.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [written])]
        simp [written]
      simp only [split, List.flatten_cons, List.append_assoc]
      exact each position (value position) _)
  simp only [List.drop_zero, written] at whole
  rw [List.drop_eq_nil_of_le (by simp)] at whole
  rw [writeValue, readValue]
  exact whole

/-- A digest is read back from its bytes, followed by any bytes, under every formats: it is a
sequence of bounded naturals, which no format of a primitive type reads. -/
theorem digest_readsBefore {carrier : Carriers} (formats : Formats carrier)
    (profile width : Nat) :
    ∀ (value : El carrier (digestType width)) (rest : List UInt8),
      readValue formats profile (digestType width)
        (writeValue formats profile (digestType width) value ++ rest) = some (value, rest) := by
  simp only [digestType, QuodLibrary.Tree.digest, Ty.eval]
  refine sequence_readsBefore formats profile fun _ byte rest => ?_
  simp only [writeValue, readValue, Quod.Datum.Bytes.readNatural_writeNatural, byte.isLt,
    dite_true]
  rfl

/-- A position, an item and what follows them, said as one chunk, read back what they write
where the item is read back before any bytes and what follows reads back what it writes. -/
theorem placed_readsBack {carrier : Carriers} (formats : Formats carrier) (profile : Nat)
    (item following : GroundTy)
    (before : ∀ value rest, readValue formats profile item
      (writeValue formats profile item value ++ rest) = some (value, rest))
    (after : ∀ value, readValue formats profile following
      (writeValue formats profile following value) = some (value, [])) :
    ∀ placed, readValue formats profile (.tuple [.nat, item, following])
      (writeValue formats profile (.tuple [.nat, item, following]) placed) =
        some (placed, []) := by
  rintro ⟨position, value, last, ⟨⟩⟩
  change Nat at position
  simp only [writeValue, readValue, writeAll, readAll, List.append_nil,
    Quod.Datum.Bytes.readNatural_writeNatural, before value, after last]
  rfl

/-- The type of an opening heard, evaluated: the position, the item and the digests of the
siblings. -/
theorem openedType_eval (width : Nat) (item : Ty) (depth : Nat) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) :
    (openedType width item depth).eval naturals families [] =
      .tuple [.nat, item.eval naturals families [], .sequence depth fun _ => digestType width] := by
  simp only [openedType, openingType, siblingsType, digestType, QuodLibrary.Tree.digest,
    Ty.eval, Ty.evalAll, Size.eval_literal]
  rw [Size.eval_literal, Size.eval_literal]
  congr 5
  funext position
  rw [Size.eval_literal]

/-- **The chunk of an opening reads back what it writes** where the format of its item reads
back what it writes before any bytes. In the chunk the item stands before the digests of the
siblings, so a format of the item that reads back only where nothing follows does not give
this: the tests carry such a format, at which the honest run of the prover and the verifier in
hand refuses. -/
theorem opened_readsBack {carrier : Carriers} (formats : Formats carrier) (profile width : Nat)
    (item : Ty) (depth : Nat)
    (before : ∀ value rest, readValue formats profile (item.eval [] [] [])
      (writeValue formats profile (item.eval [] [] []) value ++ rest) = some (value, rest)) :
    ∀ opening, readValue formats profile ((openedType width item depth).eval [] [] [])
      (writeValue formats profile ((openedType width item depth).eval [] [] []) opening) =
        some (opening, []) := by
  rw [openedType_eval]
  refine placed_readsBack formats profile _ _ before fun siblings => ?_
  have whole := sequence_readsBefore formats profile
    (fun _ => digest_readsBefore formats profile width) siblings []
  rw [List.append_nil] at whole
  exact whole

set_option warn.sorry false in
/-- **The law of the prover's code at the prover and the verifier that the reader gives.** At a
view of an assembly whose first service is the line's hash at the deployment's sizes, supplied by
the line's unit, and whose second is the tree's hash, installed; at a kind of fixed vectors of an
item and a length; where the tree's reader gives a verifier of the stage's hearer and decision
that is checked and cannot stop, and a prover of them and a speaking group that takes the claim
and a witness, at naturals of the stage's count, its claim's type and the witness's type; where
the stage's interaction at names hears at most as many commitments as the commitment and the
receipt keep handles; where the formats at the profile accept nothing but what they write; where
the format of an item at the profile reads back what it writes; and where the chunk of an opening
at the kind's depth, as the prover's code writes it, reads back what it writes: the prover and
the verifier in hand obey the law of the prover's code, at the root of the verifier's line, the
kind's label, its length and openings, and the stage's roles.

The law takes no condition on the origin of handles. At a speaking group or a hearer that makes
its handle itself, and at a decision that makes a handle or provides the kind's query itself,
the code and the compiled interaction agree: the tests carry each case, evaluated. It is owed
only at a function of the tree's hash at which the transcript at payloads compiles, so at which
two payloads committed have two handles: the record of the code answers a query by the handle
that it names, and the theory's table by the label and the root.

HOLE(tree.prover): three parts, at a function of the tree's hash and a table of seeds that agree
with the later caches.

The speaking group's run: the run of the prover in hand (`proverSpeaking` under the line's
sender) at a tagged claim and witness, from the state of two caches, is the speaking group's
program run against the line's chooser at the cells of the line at the root, with the kind's
`send` answered by the commitment (`commitPackage`): it says the chunk of each value said and the
digest of the root of the leaves of each vector said (`vectorLeaves`), which the compiled prover
says under the handler that commits at a function of the tree's hash that agrees with the cache
(`Provider.committing`, `Provider.said_committing`), names each handle by the count, as the wire
at names does (`classifyNames`), and, the compiled interaction ending along the path, so the
hearing at leaf payloads along the path at payloads, gives the transcript at which that hearing
ends, by the condition on what the program gives, at most `handles` commitments being said by
the condition on the hearing; it asks the line's hash only at the first coin of a block, at the
cell of the chunks said before it, and ends at the first coin that the slots do not draw.

The decision's run under the record: on that transcript, the decision under the record
(`recordPackage`) asks the kind's query at the handles that the transcript names and answers each
from the vector kept, as the compiled prover's queries (`Provider.recorded`) read the payload; the
positions recorded at a root are the first `openings` positions asked of it, and the openings said
are those of the theory's prover (`Provider.respond`, `openedPositions`) written as the code
writes them, which the verifier reads back as the theory's openings, as in the law of the tree's
code (`readOpening`), the chunk of an opening reading back what it writes.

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
        some (value, []))
    (readsOpenings : ∀ opening, readValue a.library.interpretation.formats profile
      ((openedType width item (depthOf length)).eval [] [] [])
      (writeValue a.library.interpretation.formats profile
        ((openedType width item (depthOf length)).eval [] [] []) opening) = some (opening, [])) :
    TreeProverLaw a (providerRoot purpose profile lineWidth lineCapacity width handles openings
        signature hearer decision kind item length)
      profile ⟨kind.key, [], []⟩ length openings signature.roles.length hearer decision speaker
      verify prove naturals claim witness := sorry

end

end QuodLibrary.Tree
