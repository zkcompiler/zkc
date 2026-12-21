module

public import QuodLibrary.Provider.Datum

/-!
# The prover of a provider, over a commitment's programs

The prover's side of the provider's code, written once for every commitment: the code that a
provider's reader gives as its prover, inside the line's sender. Of the claim and a witness, the
description's speaking group runs under the commitment of the provider, then the stage's
decision under a record of its queries, then what the commitment opens of each handle made is
said. A commitment gives three programs that this code calls (`ProverPrograms`), and nothing
here names a hash, a tree or the shape of what is kept.

**A commitment's programs.** `keep`: of a vector, what the prover keeps of it, asking the hash.
`root`: of what is kept, the commitment. `openAsked`: of a vector, what is kept of it and the
positions asked at its handle, the openings said for it, as many as the bound of the openings.
The positions asked are a sequence of that bound, a position where one was recorded and none
after them, so what the commitment says where fewer positions were asked than the bound is its
own, as in the theory (`Demonstrandum.Hashed.Opener`).

**The commitment** (`commitPackage`) provides the kind's send. Of a vector it calls `keep` and
`root`, says the commitment through `send`, puts the vector and what is kept at the count of the
handles made, and replies the handle that the count names, as the receipt names the handle that
it hears. Past the most handles it rejects, after the commitment is said, as the receipt does
after it is heard.

**The record** (`recordPackage`) provides the kind's query, as the answers of the provider do,
from the vectors kept: the item of the vector at the handle's name at the index asked. It puts
the index among the positions asked at that name, and rejects where the name holds no vector or
holds as many positions as the bound.

**The prover** (`proverSpeaking`). The speaking group's program gives the stage's transcript
first, so the decision is run on what the speaking group gives, under the record, with no replay
of the hearer. Then, for each handle made in order, it calls `openAsked` at the vector, what is
kept and the positions asked there, and says each opening that it gives through `send`.

The state of each package is kept in stores (`putCode`, `readCode`), so no body here grows with
the length of a vector, the handles or the openings.

SKELETON: real for the code.
-/

namespace QuodLibrary.Provider

open Quod.Datum

@[expose] public section

/-- **The prover's programs of a commitment**, beside what the verifier reads of it. -/
structure ProverPrograms extends CommitmentCode where
  /-- The written type of what the prover keeps of a vector. -/
  kept : Ty
  /-- The vocabulary of the prover's unit. -/
  proverVocabulary : Vocabulary
  /-- The static sizes of the calls of the three programs. -/
  proverStatics : List Size
  /-- Of a vector, what the prover keeps of it, asking the hash. -/
  keep : Resolved
  /-- Of what is kept, the commitment. -/
  root : Resolved
  /-- Of a vector, what is kept of it and the positions asked at its handle, the openings said
  for it. -/
  openAsked : Resolved

/-! ## The state of the packages -/

/-- The vector of a handle, or none where the handle has not been made. -/
def vectorSlot (kind : KindDecl) : Ty := .variant [Core.unit, kind.payload]

/-- The vectors of at most `handles` handles. -/
def vectorsType (kind : KindDecl) (handles : Nat) : Ty :=
  .sequence (vectorSlot kind) (.literal handles)

/-- What is kept of the vector of a handle, or none where the handle has not been made. -/
def keptSlot (kept : Ty) : Ty := .variant [Core.unit, kept]

/-- What is kept at each of at most `handles` handles. -/
def keptsType (kept : Ty) (handles : Nat) : Ty := .sequence (keptSlot kept) (.literal handles)

/-- The state of the commitment: the count of the handles made, their vectors and what is kept
of each. -/
def commitState (kept : Ty) (handles : Nat) (kind : KindDecl) : Ty :=
  .tuple [.nat, vectorsType kind handles, keptsType kept handles]

/-- A position asked, or none past the positions asked. -/
def askedSlot (kind : KindDecl) : Ty := .variant [Core.unit, kind.index]

/-- The positions asked at a handle: at most `openings`, in the order asked, none after them. -/
def askedType (kind : KindDecl) (openings : Nat) : Ty :=
  .sequence (askedSlot kind) (.literal openings)

/-- What the record holds of a handle: the count of the positions asked there, and them. -/
def askedEntry (kind : KindDecl) (openings : Nat) : Ty := .tuple [.nat, askedType kind openings]

/-- What the record holds of at most `handles` handles. -/
def entriesType (kind : KindDecl) (handles openings : Nat) : Ty :=
  .sequence (askedEntry kind openings) (.literal handles)

/-- The state of the record: the state of the commitment, and the positions asked at each
handle. -/
def recordState (kept : Ty) (handles openings : Nat) (kind : KindDecl) : Ty :=
  .tuple [commitState kept handles kind, entriesType kind handles openings]

/-- The openings that a commitment says of a handle. -/
def saidType (opening : Ty) (openings : Nat) : Ty := .sequence opening (.literal openings)

variable (code : ProverPrograms)

/-! ## The commitment -/

/-- The code of the commitment, over the state and the vector sent: what is kept of the vector
(`keep`, the first slot) and its commitment (`root`, the second), said through `send`; the put
of the vector at the count, which rejects past the bound, and of what is kept; the handle that
the count names, and the state with the count after. -/
def commitCode (handles : Nat) (kind : KindDecl) {V : Type} (held vector : V) :
    Binders.Code V :=
  .compute .nat (.project held 0) fun count =>
  .compute (vectorsType kind handles) (.project held 1) fun vectors =>
  .compute (keptsType code.kept handles) (.project held 2) fun kepts =>
  .call code.kept 0 code.proverStatics [vector] fun kept =>
  .call code.com 1 code.proverStatics [kept] fun root =>
  .op Core.unit Core.send.key ⟨[], [code.com]⟩ [root] fun _ =>
  .compute (vectorSlot kind) (.inject 1 vector) fun vectorHeld =>
  putCode (vectorSlot kind) (.literal handles) vectors count vectorHeld fun put =>
  .compute .nat (.project put 0) fun next =>
  .compute (vectorsType kind handles) (.project put 1) fun vectorsAfter =>
  .compute (keptSlot code.kept) (.inject 1 kept) fun keptHeld =>
  putCode (keptSlot code.kept) (.literal handles) kepts count keptHeld fun putKept =>
  .compute (keptsType code.kept handles) (.project putKept 1) fun keptsAfter =>
  .compute kind.handle (.namedHandle kind.key ⟨[], []⟩ count) fun handle =>
  .compute (commitState code.kept handles kind) (.tuple [next, vectorsAfter, keptsAfter])
    fun after =>
  .compute (.tuple [commitState code.kept handles kind, kind.handle]) (.tuple [after, handle])
    .ret

/-- The body of the commitment: in scope are the state and the vector. -/
def commitBody (handles : Nat) (kind : KindDecl) : Body :=
  (commitCode code handles kind (V := Nat) 0 1).body 2

/-- The keys of the operations that `keep` and `root` leave unbound, each once: what the
commitment's package uses besides `send`. -/
def commitKeys : List OperationKey :=
  (code.keep.signature.interface.keys ++ code.root.signature.interface.keys).eraseDups

/-- **The commitment of the provider's prover** at a kind of fixed vectors: it calls `keep` and
`root` (its two slots), says the commitment through the line, keeps the vector and what the
commitment keeps of it, and replies the handle that the count names. It makes handles. -/
def commitPackage (types : List TypeDecl) (handles : Nat) (kind : KindDecl) : Package where
  vocabulary := providerVocabulary types code.proverVocabulary.functions
    code.proverVocabulary.operations kind
  families := []
  interfaces := []
  slots := [code.keep.signature, code.root.signature]
  packages := []
  naturals := 0
  parameters := []
  state := commitState code.kept handles kind
  uses := ⟨Core.send.key :: commitKeys code, []⟩
  operations := [(.ofKind kind.key .send, commitBody code handles kind)]

/-! ## The record -/

/-- The code of the record, over the state, the handle and the index: the name of the handle,
the read of the vector at the name, which rejects at a name past the bound and where the name
holds no vector; the item of the vector at the index; and the index put among the positions
asked at the name, which rejects where they are as many as the bound. -/
def recordCode (item : Ty) (length handles openings : Nat) (kind : KindDecl) {V : Type}
    (held handle index : V) : Binders.Code V :=
  .compute .nat (.handleName handle) fun name =>
  .compute (commitState code.kept handles kind) (.project held 0) fun committed =>
  .compute (vectorsType kind handles) (.project committed 1) fun vectors =>
  .compute (entriesType kind handles openings) (.project held 1) fun entries =>
  readCode (vectorSlot kind) (.literal handles) vectors name fun slot =>
  .cases item slot [
    fun _ => rejected item,
    fun vector =>
      .compute item
        (.function Core.sequenceItem.key ⟨[.literal length], [item]⟩ [vector, index]) .ret]
    fun answer =>
  readCode (askedEntry kind openings) (.literal handles) entries name fun entry =>
  .compute .nat (.project entry 0) fun count =>
  .compute (askedType kind openings) (.project entry 1) fun asked =>
  .compute (askedSlot kind) (.inject 1 index) fun fresh =>
  putCode (askedSlot kind) (.literal openings) asked count fresh fun put =>
  putCode (askedEntry kind openings) (.literal handles) entries name put fun stored =>
  .compute (entriesType kind handles openings) (.project stored 1) fun entriesAfter =>
  .compute (recordState code.kept handles openings kind) (.tuple [committed, entriesAfter])
    fun after =>
  .compute (.tuple [recordState code.kept handles openings kind, item]) (.tuple [after, answer])
    .ret

/-- The body of the record: in scope are the state, the handle and the index. -/
def recordBody (item : Ty) (length handles openings : Nat) (kind : KindDecl) : Body :=
  (recordCode code item length handles openings kind (V := Nat) 0 1 2).body 3

/-- **The record of the provider's prover** at the same kind: the query answers from the vectors
kept, and the positions asked at each handle are recorded in order. It asks nothing outward and
makes no handle. -/
def recordPackage (types : List TypeDecl) (handles openings : Nat) (kind : KindDecl)
    (item : Ty) (length : Nat) : Package where
  vocabulary := providerVocabulary types code.proverVocabulary.functions
    code.proverVocabulary.operations kind
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := recordState code.kept handles openings kind
  uses := ⟨[], []⟩
  operations := [(.ofKind kind.key .query, recordBody code item length handles openings kind)]

/-! ## The openings -/

/-- What a round of the saying gives: the carried unit and no item. -/
def saidRound : Ty := .tuple [Core.unit, Core.unit]

/-- A round of the saying of the handles, over the carried unit, the vector of the handle, what
is kept of it and what the record holds of it: where the handle was made, the openings that the
commitment says of it (`openAsked`, the third slot) at the positions asked there, each said
through `send`. A handle that holds a vector and nothing kept is a rejection. -/
def handleSaid (openings : Nat) (kind : KindDecl) {V : Type}
    (carried held keptHeld entry : V) : Binders.Code V :=
  .cases saidRound held [
    fun _ => .compute saidRound (.tuple [carried, carried]) .ret,
    fun vector =>
      .cases saidRound keptHeld [
        fun _ => rejected saidRound,
        fun kept =>
          .compute (askedType kind openings) (.project entry 1) fun asked =>
          .call (saidType code.opening openings) 2 code.proverStatics [vector, kept, asked]
            fun said =>
          .loop (.tuple [Core.unit, .sequence Core.unit (.literal openings)])
            (.literal openings) Core.unit carried [said] Core.unit
            (fun going => .item fun opening => .code
              (.op Core.unit Core.send.key ⟨[], [code.opening]⟩ [opening] fun _ =>
                .compute saidRound (.tuple [going, going]) .ret)) fun _ =>
          .compute saidRound (.tuple [carried, carried]) .ret] .ret] .ret

/-- **The openings of the handles made**, over the vectors, what is kept and what the record
holds: one loop over the handles, each handle made saying its openings. -/
def openingsSaid (handles openings : Nat) (kind : KindDecl) {V : Type}
    (vectors kepts entries : V) (rest : V → Binders.Code V) : Binders.Code V :=
  .compute Core.unit (.tuple []) fun nothing =>
  .loop (.tuple [Core.unit, .sequence Core.unit (.literal handles)]) (.literal handles)
    Core.unit nothing [vectors, kepts, entries] Core.unit
    (fun carried => .item fun held => .item fun keptHeld => .item fun entry =>
      .code (handleSaid code openings kind carried held keptHeld entry)) rest

/-! ## The prover -/

/-- The keys of the operations that the three programs leave unbound, each once: what the
prover performs besides `send`, `getCoin` and the description's. -/
def programKeys : List OperationKey :=
  (code.keep.signature.interface.keys ++ code.root.signature.interface.keys ++
    code.openAsked.signature.interface.keys).eraseDups

/-- What the prover performs: what the line's sender provides (`send`, `getCoin`), what the
commitment's programs perform, and what the speaking group and the decision perform but the
kind's send and query, which the commitment and the record provide. -/
def proverInterface (kind : KindDecl) (speaker decision : Signature) : Interface :=
  ⟨([Core.send.key, Core.getCoin.key] ++ programKeys code ++
    (speaker.interface.keys ++ decision.interface.keys).filter fun key =>
      key != .ofKind kind.key .send && key != .ofKind kind.key .query).eraseDups, []⟩

/-- The transcript that the speaking group gives: the first part of what it gives. -/
def spokenTranscript (spoken : Ty) : Ty :=
  match spoken with
  | .tuple (first :: _) => first
  | _ => spoken

/-- The code of the prover, over the claim and the witness: the state of no handle, the speaking
group (the first slot) under the commitment (the first package) from it; the record of no
position asked, the decision (the second slot) on the claim and the transcript under the record
(the second package) from it; and the openings of each handle made. It gives what the speaking
group gives. -/
def proverSpeakingCode (naturals roles : Nat) (spoken output : Ty) (handles openings : Nat)
    (kind : KindDecl) {V : Type} (claim witness : V) : Binders.Code V :=
  let state := commitState code.kept handles kind
  let recorded := recordState code.kept handles openings kind
  .compute .nat (.natural (.literal 0)) fun zero =>
  .compute Core.unit (.tuple []) fun nothing =>
  .compute (vectorSlot kind) (.inject 0 nothing) fun noVector =>
  .compute (keptSlot code.kept) (.inject 0 nothing) fun noKept =>
  .compute (vectorsType kind handles) (.sequence (List.replicate handles noVector))
    fun vectors =>
  .compute (keptsType code.kept handles) (.sequence (List.replicate handles noKept)) fun kepts =>
  .compute state (.tuple [zero, vectors, kepts]) fun start =>
  .under (.tuple [spoken, state])
    (.call spoken 0 ((List.range (naturals + roles)).map Size.parameter) [claim, witness] .ret)
    0 [] [] start fun ran =>
  .compute spoken (.project ran 0) fun said =>
  .compute state (.project ran 1) fun made =>
  .compute (spokenTranscript spoken) (.project said 0) fun heard =>
  .compute (askedSlot kind) (.inject 0 nothing) fun unasked =>
  .compute (askedType kind openings) (.sequence (List.replicate openings unasked)) fun none =>
  .compute (askedEntry kind openings) (.tuple [zero, none]) fun entry =>
  .compute (entriesType kind handles openings) (.sequence (List.replicate handles entry))
    fun entries =>
  .compute recorded (.tuple [made, entries]) fun begun =>
  .under (.tuple [output, recorded])
    (.call output 1 ((List.range naturals).map Size.parameter) [claim, heard] .ret)
    1 [] [] begun fun decided =>
  .compute recorded (.project decided 1) fun last =>
  .compute state (.project last 0) fun keptState =>
  .compute (entriesType kind handles openings) (.project last 1) fun asked =>
  .compute (vectorsType kind handles) (.project keptState 1) fun keptVectors =>
  .compute (keptsType code.kept handles) (.project keptState 2) fun keptAll =>
  openingsSaid code handles openings kind keptVectors keptAll asked fun _ =>
  .ret said

/-- **The prover of the provider**, inside the line's sender: of the claim and a witness, the
speaking group's program (its first slot) under the commitment (its first package) from no
handle; the stage's decision (its second slot) on the claim and the transcript that the speaking
group gives, under the record (its second package); and the openings that the commitment says
(`openAsked`, its third slot) of each handle made, said through the line. It gives what the
speaking group gives. -/
def proverSpeaking (vocabulary : Vocabulary) (naturals roles : Nat) (claim witness : Ty)
    (speaker decision : Signature) (commit record : PackageSignature) (handles openings : Nat)
    (kind : KindDecl) : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [speaker, decision, code.openAsked.signature]
  packages := [commit, record]
  signature := ⟨naturals + roles, [claim, witness], speaker.result,
    proverInterface code kind speaker decision⟩
  body := (proverSpeakingCode code naturals roles speaker.result decision.result handles
    openings kind (V := Nat) 0 1).body 2

end

end QuodLibrary.Provider
