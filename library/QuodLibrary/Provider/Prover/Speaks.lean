module

public import QuodLibrary.Provider.Compiled
public import Demonstrandum.Bridge.Line.Speaker
public import Demonstrandum.Theory.Provider.Complete
public import Demonstrandum.Theory.Provider.Opener

/-!
# The law of acceptance of the prover's code of a provider

The prover of a provider (`proverSpeaking`) runs the speaking group's program under a
commitment that keeps each vector said and says its commitment through the line, then the stage's
decision on the transcript that the program gives under a record of the positions asked, then
what the commitment opens of each handle made. In the theory, the prover of the interaction
compiled by the provider of a commitment over a hash (`Provider.speaking`) is a prover at
payloads, a program at the wire that returns the view, under the handler that commits each
payload said, and then the prover that the commitment's opener gives for the opening phase, at
the queries that the decision asks at the view returned (`Provider.speaking_ends`). This module
states the law that ties the two, once for every commitment: nothing in it names a commitment's
hash or the shape of what it keeps.

**The speaking group at names** (`namesSpeaking`). The program is read at the wire of the
interaction at names with payloads (`classifyNames`): a `send` says the chunk of its value; a
`getCoin` awaits the coin of its type; the kind's `send` at the label says the payload of the
vector (`payloadOf`, the commitment's own reading of a vector) as the oracle message of the
label, and replies the handle that the count of the oracle messages said before names, as the
commitment and the hearing at names name it; every other operation and every end is the
speaker's own. The program gives a result whose first item is the transcript, so the prover of
the theory is the program at the wire with the first item of its result returned (`givenView`).

**The line's chooser** (`lineChoose`). At a path of the compiled interaction, the coin is the
draw of the seed of the cell of the chunks said along it, a commitment's chunk being its written
form (`chunkOf`), at the index of the coin in its block. The opening phase draws no coin, so the
chunks of openings are never read by a draw.

**The law** (`ProverAccepts`). Every outcome of the honest run of the prover and the verifier in
hand accepts, where the slots draw every coin of the path that the compiled prover says and the
compiled interaction accepts its end. The goals of completeness take that much
(`QuodLibrary.Provider.hashedComplete`). The state after the run and the cells of the line are
not in it.

SKELETON: real for the definitions and the statement of the law.
-/

namespace QuodLibrary.Provider

open Quod.Datum Demonstrandum OracleSpec OracleComp

@[expose] public section

section Speaker

variable {v : Vocabulary} (I : Interpretation v)

/-- A path of the interaction at names with the payload of each oracle message. -/
abbrev PayloadPath (Payload : OracleLabel → Type) :=
  Path (Heard (List UInt8) OracleLabel (Provider.Unsalted Payload)) (CoinTypeOf v) (CoinOf I)

/-- A speaker at names with the payload of each oracle message. -/
abbrev PayloadSpeaking (Payload : OracleLabel → Type) (α : Type) : Type :=
  Speaking (signature I)
    (Heard (List UInt8) OracleLabel (Provider.Unsalted Payload)) (CoinOf I) α

/-- **The wire at names read off a program of the speaking group**, at the payload of a vector of
the kind's label (`payloadOf`): a `send` says the chunk of its value; a `getCoin` awaits the coin of
its type; the kind's `send` at the label says the payload of the vector as the oracle message of the
label, and replies the handle that the count of the oracle messages said before names; every other
operation and every end is the speaker's own. -/
def classifyNames {Payload : OracleLabel → Type} (profile : Nat) (label : OracleLabel)
    (payloadOf : Val I.carrier → Payload label) :
    QueryImpl (signature I) (StateT Nat (PayloadSpeaking I Payload)) :=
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
          Speaking.say (.oracle label ((), payloadOf value)) >>=
            fun _ => pure (reply, count + 1)
        | _, _ => leave I .fault
      else (liftM ((wireSpec (Heard (List UInt8) OracleLabel
          (Provider.Unsalted Payload)) (CoinOf I) + signature I).query
            (.inr (.inl operation))) : PayloadSpeaking I Payload _) >>= fun value =>
        pure (value, count)
    | .inr which => StateT.mk fun _ => leave I which⟩

/-- **The speaking group at names**: its program read at the wire at names, from no oracle message
said. -/
def namesSpeaking {Payload : OracleLabel → Type} (profile : Nat) (label : OracleLabel)
    (payloadOf : Val I.carrier → Payload label) (speaking : Process I (Val I.carrier)) :
    PayloadSpeaking I Payload (Val I.carrier) :=
  (fun out => out.1) <$> (simulateQ (classifyNames I profile label payloadOf) speaking).run 0

/-- A path of the compiled interaction of a provider whose commitments are `D`. -/
abbrev CompiledPath (D : Type) :=
  Path (Heard (List UInt8) OracleLabel fun _ => D) (CoinTypeOf v) (CoinOf I)

/-- The view that a result of the speaking group gives: its first item. -/
def givenView : Val I.carrier → Val I.carrier
  | .tuple (first :: _) => first
  | other => other

end Speaker

section Chooser

variable {v : Vocabulary} (I : Interpretation v)

/-- The chunk that the code says for a message of the compiled interaction: a plain chunk as
itself, a commitment as its chunk (`chunkOf`). -/
def compiledChunk {D : Type} (chunkOf : D → List UInt8) :
    Heard (List UInt8) OracleLabel (fun _ => D) → List UInt8
  | .plain chunk => chunk
  | .oracle _ digest => chunkOf digest

/-- The chunks of the messages along a path of the compiled interaction. -/
def compiledChunks {D : Type} (chunkOf : D → List UInt8) (path : CompiledPath I D) :
    List (List UInt8) :=
  (Path.messages path).map (compiledChunk chunkOf)

/-- **The line's chooser on paths of the compiled interaction**: at a path, the coin of a type is
the draw of the seed of the chunks said along it, at the index of the coin in its block, and another
choice where the seed draws none. -/
def lineChoose {Seed D : Type} (chunkOf : D → List UInt8)
    (draw : Nat → (type : CoinTypeOf v) → Seed → Option (CoinOf I type))
    (seeds : List (List UInt8) → Seed)
    (otherwise : CompiledPath I D → (type : CoinTypeOf v) → CoinOf I type) :
    CompiledPath I D → (type : CoinTypeOf v) → CoinOf I type :=
  fun before type =>
    (draw (Path.coinsSince before) type (seeds (compiledChunks I chunkOf before))).getD
      (otherwise before type)

end Chooser

section Law

variable {v : Vocabulary} {lineWidth lineCapacity : Nat} {A D : Type} [DecidableEq A]
  [DecidableEq D] [SampleableType D]
  (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) A D)
  {Payload : OracleLabel → Type}
  (C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
    (AnswerOf a.library.interpretation) Payload)
  (opener : Hashed.Opener A D (List UInt8) OracleLabel Payload)

/-- **The provider of a commitment over a hash, at the prover that its opener gives.** -/
abbrev hashedProvider :=
  C.provider (CoinType := CoinTypeOf v) (Coin := CoinOf a.library.interpretation)
    (opener.prover C)

/-- The draw of the line's slots at a seed. -/
abbrev lineDraw :=
  slotDraw (Fin lineWidth → Fin 256) lineCapacity (slotCoin a.library.interpretation lineWidth)

/-- The hearing at payloads of the stage at a tagged claim: the interaction at names, read at the
payloads of the commitment. -/
noncomputable abbrev payloadHearing (profile : Nat) (hearer decision : Resolved)
    (naturals : List Nat) (claim : GroundTy)
    (tagged : List UInt8 × El a.library.interpretation.carrier claim) :=
  (NamedInteraction.ideal (taggedNames a profile hearer decision naturals claim) (fun _ => Unit)
    C.read).hearing tagged

/-- The interaction that the provider of a commitment compiles of the stage at names, at the bounds
of the openings. -/
noncomputable abbrev hashedCompiled (most : OracleLabel → Nat) (profile : Nat)
    (hearer decision : Resolved) (naturals : List Nat) (claim : GroundTy) :=
  (hashedProvider a C opener).compile most (taggedNames a profile hearer decision naturals claim)

/-- **What the speaking group's program gives compiles**: its result has the transcript as its first
item, and the transcript compiles at the provider (`Provider.Compiles`). -/
def HashedCompiles (profile : Nat) (most : OracleLabel → Nat) (hearer decision : Resolved)
    (naturals : List Nat) (claim : GroundTy)
    (tagged : List UInt8 × El a.library.interpretation.carrier claim)
    (transcript : Val a.library.interpretation.carrier ×
      Handles OracleLabel (Provider.Unsalted Payload))
    (result : Val a.library.interpretation.carrier) : Prop :=
  (∃ rest, result = .tuple (transcript.1 :: rest)) ∧
    (hashedProvider a C opener).Compiles most
      (taggedNames a profile hearer decision naturals claim) tagged transcript transcript.1

/-! ## The law of acceptance -/

/-- **The law of acceptance of the prover's code, at a commitment over a hash.** At a tagged claim
and a witness, where the speaking group's program at the wire gives first the transcript at which
the hearing at payloads ends, whenever it returns against a chooser of coins with a path along which
that hearing ends: every outcome of the honest run of the prover and the verifier, from every pair
of caches, has a table of seeds, a function of the hash and a choice of the coins that no slot draws
at which, where the compiled prover of the program ends the hearing at names at a transcript that
compiles, the outcome accepts whenever that prover returns against the line's chooser with a path
along which the compiled interaction ends, the slots draw every coin of that path, and the compiled
interaction accepts its end. The law says nothing of the state that the run leaves or of the cells
of the line, which no goal of completeness reads. -/
structure ProverAccepts [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (label : OracleLabel) (payloadOf : Val a.library.interpretation.carrier → Payload label)
    (chunkOf : D → List UInt8)
    (root : ByteArray) (profile : Nat) (most : OracleLabel → Nat) (roles : Nat)
    (hearer decision speaker verify prove : Resolved) (naturals : List Nat)
    (claim witness : GroundTy) : Prop where
  runs : ∀ (submitted : ElAll a.model.interpretation.carrier [.bytes, claim, witness]),
    (∀ (choose : PayloadPath a.library.interpretation Payload → (type : CoinTypeOf v) →
        CoinOf a.library.interpretation type) result path transcript,
      Speaking.said (m := Option) ⟨fun _ => none⟩ (fun before type => some (choose before type))
        (namesSpeaking a.library.interpretation profile label payloadOf
          (meaning a.library.interpretation speaker (naturals ++ List.range roles)
            [encode a.library.interpretation.carrier claim submitted.2.1,
              encode a.library.interpretation.carrier witness submitted.2.2.1])) [] =
        some (result, path) →
      (payloadHearing a C profile hearer decision naturals claim
        (submitted.1.data.toList, submitted.2.1)).advance path = some (.done transcript) →
      ∃ rest, result = .tuple (transcript.1 :: rest)) →
    ∀ (lineCache : (ByteArray →ₒ QuodLibrary.Transport.Seed lineWidth lineCapacity).QueryCache)
      (hashCache : (A →ₒ D).QueryCache),
    ∀ ended ∈ support ((a.model.honest verify prove naturals .bytes
        [encode a.model.interpretation.carrier .bytes submitted.1,
          encode a.model.interpretation.carrier claim submitted.2.1]
        (encode a.model.interpretation.carrier witness submitted.2.2.1)).run
          (a.state lineCache hashCache)),
      ∃ (seeds : ByteArray → QuodLibrary.Transport.Seed lineWidth lineCapacity)
        (answers : QueryImpl (A →ₒ D) Id)
        (otherwise : CompiledPath a.library.interpretation D → (type : CoinTypeOf v) →
          CoinOf a.library.interpretation type),
          Ends ((NamedInteraction.over (taggedNames a profile hearer decision naturals claim)
              (Provider.Unsalted Payload)).hearing
                (submitted.1.data.toList, submitted.2.1))
            ((hashedProvider a C opener).Compiles most
              (taggedNames a profile hearer decision naturals claim)
              (submitted.1.data.toList, submitted.2.1))
            (Speaking.said (m := Option) ⟨fun _ => none⟩
              (fun path type => some (lineChoose a.library.interpretation chunkOf
                (lineDraw a) (fun chunks => seeds (taggedLine a.library.interpretation root
                  profile naturals claim ((submitted.1.data.toList, submitted.2.1), chunks)))
                otherwise (Path.mapHeard (Heard.mapHandle
                  ((hashedProvider a C opener).commitHandle answers)) path) type))
              (givenView a.library.interpretation <$>
                namesSpeaking a.library.interpretation profile label payloadOf
                  (meaning a.library.interpretation speaker (naturals ++ List.range roles)
                    [encode a.library.interpretation.carrier claim submitted.2.1,
                      encode a.library.interpretation.carrier witness submitted.2.2.1])) []) →
          ∀ path transcript,
            Speaking.said (m := Option)
                ((⟨fun _ => none⟩ : QueryImpl (signature a.library.interpretation) Option) +
                  answering answers)
              (fun before type => some (lineChoose a.library.interpretation chunkOf
                (lineDraw a) (fun chunks => seeds (taggedLine a.library.interpretation root
                  profile naturals claim ((submitted.1.data.toList, submitted.2.1), chunks)))
                otherwise before type))
              ((hashedProvider a C opener).speaking most
                (taggedNames a profile hearer decision naturals claim)
                (givenView a.library.interpretation <$>
                  namesSpeaking a.library.interpretation profile label payloadOf
                    (meaning a.library.interpretation speaker (naturals ++ List.range roles)
                      [encode a.library.interpretation.carrier claim submitted.2.1,
                        encode a.library.interpretation.carrier witness submitted.2.2.1]))
                (submitted.1.data.toList, submitted.2.1)) [] = some ((), path) →
            ((hashedCompiled a C opener most profile hearer decision naturals claim).hearing
                (submitted.1.data.toList, submitted.2.1)).advance path = some (.done transcript) →
            (∀ before type value rest, path = before ++ .coin type value :: rest →
                (lineDraw a (Path.coinsSince before) type
                  (seeds (taggedLine a.library.interpretation root profile naturals claim
                    ((submitted.1.data.toList, submitted.2.1),
                      compiledChunks a.library.interpretation chunkOf before)))).isSome) →
            (∃ output, ((hashedCompiled a C opener most profile hearer decision naturals
              claim).answered answers).accepts (submitted.1.data.toList, submitted.2.1)
                transcript output) →
            ended.1 = true

end Law

end

end QuodLibrary.Provider
