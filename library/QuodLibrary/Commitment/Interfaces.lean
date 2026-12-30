module

public import Demonstrandum.Bridge.Opening.Grounds
public import Demonstrandum.Bridge.Opening.Names
public import Demonstrandum.Theory.Opening.Games
public import Demonstrandum.Theory.Opening.Acceptance
public import Demonstrandum.Theory.Opening.Prover
public import Demonstrandum.Theory.Hash.Tree
public import Demonstrandum.Theory.Interaction.Through
public import Demonstrandum.Statement.Ideal.RandomOracle
public import QuodLibrary.Digest.Spec
public import QuodLibrary.HashTree.Datum

/-!
# The interfaces of a commitment and its changes of presentation

The fixed functions of the tree's two operations are one function of the theory (`TreeAnswers`):
the hash of a leaf at bytes and of a node at two digests, asked as operations at values (`askAt`),
give the theory's answers, written. Fixed functions that answer the operations of a port of a hash
by what the port asks, and no other operation, are `portAnswers`; they give nothing at the
interaction where no key of the port is of it (`portAnswers_quiet`). A tree of the theory is kept
as its rows (`rowsOf`): every level but the root, the leaves first. Its leaves are the answers in
their format and empty leaves past the length (`leavesOf`). The reader of a place (`stageReader`)
reads a commitment where the hearer hears one, and the raw chunk everywhere else.

A presentation (`Presentation`) carries the labels, commitments, positions, replies and evidence at
some types to those of rules, and gives rules at those types (`Presentation.rules`). What it keeps
is stated as three propositions: the separate condition (`Presentation.KeepsSeparate`), the passing
of the honest opening (`Presentation.KeepsOpens`) and the bound of the commitment's game
(`Presentation.KeepsBound`). The rules of a payload committed as itself (`clearRules`) have a game
that no player wins, stated as `ClearRules.Unbeaten`. At labels whose type of commitments has no
value, the rules extract from no commitment and their check passes (`unserved`), and the prover
exists where no payload is committed (`unservedProver`).

SKELETON: real.
-/

@[expose] public section

/-! ## Interfaces of the tree, stage reading and presentation laws -/

namespace QuodLibrary.Commitment

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment


variable {v : Vocabulary} (I : Interpretation v)

/-! ## What a commitment owes, at fixed functions -/

/-- An operation at values, its reply in the universal form. -/
def askAt (key : OperationKey) (values : List (Val I.carrier)) : Process I (Val I.carrier) :=
  match Operation.ofValues I key [] [] values with
  | .ok operation => encode I.carrier _ <$> perform operation
  | .error which => exit which

variable {I} in
/-- An operation that is not of the interaction, asked at values, has the answer of the fixed
functions with nothing at the interaction. -/
theorem ask_quieted (fixed : (operation : Operation I) → Option (El I.carrier operation.reply))
    (key : OperationKey) (values : List (Val I.carrier))
    (plain : Core.isInteraction key = false) :
    simulateQ (fixedAll I (quieted fixed)) (askAt I key values) =
      simulateQ (fixedAll I fixed) (askAt I key values) := by
  unfold askAt
  cases given : Operation.ofValues I key [] [] values with
  | error which => rfl
  | ok operation =>
    have unchanged : quieted fixed operation = fixed operation := by
      unfold quieted
      exact ite_eq_right (by rw [Effects.actualKey given, plain]; simp)
    dsimp only
    rw [simulateQ_map, simulateQ_map, simulateQ_perform, simulateQ_perform]
    exact congrArg (encode I.carrier operation.reply <$> ·) unchanged

/-- **The fixed functions of the answers of a hash at a port**: an operation of the port's keys has
the answer at what the port asks, and no other operation has one. -/
def portAnswers {keys : List OperationKey} {X Y : Type} (port : Ideal.Port I keys X Y)
    (answers : QueryImpl (X →ₒ Y) Id) (operation : Operation I) :
    Option (El I.carrier operation.reply) :=
  if inside : within keys operation = true then
    let asked := port.project ⟨operation, inside⟩
    some (cast asked.property (answers asked.val))
  else none

/-- Where no key of the port is of the interaction, those fixed functions give nothing at an
operation of the interaction. -/
theorem portAnswers_quiet {keys : List OperationKey} {X Y : Type} (port : Ideal.Port I keys X Y)
    (plain : ∀ key ∈ keys, Core.isInteraction key = false) (answers : QueryImpl (X →ₒ Y) Id)
    (operation : Operation I) (is : Core.isInteraction operation.declaration.key = true) :
    portAnswers I port answers operation = none := by
  unfold portAnswers
  refine dite_eq_right_of_eq_false (eq_false fun inside => ?_)
  rw [within, List.contains_iff_mem] at inside
  rw [plain _ inside] at is
  cases is

/-- The fixed functions of the tree's two operations, as one function of the theory. -/
structure TreeAnswers (use : Key) (width : Nat) (digest : GroundTy)
    (fixed : (operation : Operation I) → Option (El I.carrier operation.reply))
    (answers : QueryImpl (TreeHash (List UInt8) (El I.carrier digest)) Id) : Prop where
  /-- The type is that of what the hashes reply. -/
  type : digest = QuodLibrary.Digest.digestType width
  /-- The hash of a leaf, asked at bytes, gives the answer at the bytes, written. -/
  leaf : ∀ bytes : ByteArray, simulateQ (fixedAll I fixed)
    (askAt I (QuodLibrary.HashTree.leafHash use width).key [.bytes bytes]) =
      some (encode I.carrier digest (answers (.inl bytes.data.toList)))
  /-- The hash of a node, asked at two digests written, gives the answer at the two, written. -/
  node : ∀ left right, simulateQ (fixedAll I fixed)
    (askAt I (QuodLibrary.HashTree.nodeHash use width).key
      [encode I.carrier digest left, encode I.carrier digest right]) =
      some (encode I.carrier digest (answers (.inr (left, right))))

/-- A tree of the theory as the rows that the code keeps: every level but the root, the leaves
first. -/
def rowsOf {Digest : Type} : {depth : Nat} → DigestTree Digest depth → List (List Digest)
  | 0, .leaf _ => []
  | _ + 1, .node _ left right =>
    (List.zipWith (· ++ ·) (rowsOf left) (rowsOf right)) ++ [[left.digest, right.digest]]

open QuodLibrary.HashTree (Layout)

section Tree

variable (use : Key) (profile width : Nat) (types : List TypeDecl) (kind : KindDecl)
  (layout : Layout)
  (naturals : List Nat) (digest : GroundTy)

/-- The leaves of the theory's tree: each answer in its format, and empty leaves past the
length. -/
def leavesOf {item : GroundTy} (items : List (El I.carrier item)) (depth : Nat) :
    Fin (2 ^ depth) → List UInt8 :=
  fun place => (items[place.val]?.map (writeValue I.formats profile item)).getD []

end Tree

/-! ## The chunks as messages of the compiled interaction -/

/-- **The reader of a place**: a commitment where the hearer hears one, at its label's type, and the
raw chunk everywhere else, so also at every query of the decision: the reader needs neither the
label nor the position that a query asks. `kindAt` is what the hearer hears at a place. -/
def stageReader (profile : Nat) (g : Grounds)
    (kindAt : List (Heard (List UInt8) OracleLabel (Name OracleLabel)) → Option (Option
      OracleLabel))
    (place : List (List UInt8)) (said : List UInt8) :
    Option (Heard (List UInt8) OracleLabel (ComOf I g)) :=
  match kindAt (namedPlace kindAt place) with
  | some (some label) => (chunkReader I profile (g.com label) said).map (.oracle label)
  | _ => some (.plain said)

/-! ## Changes of presentation

The theory's hashes `HashTree.hash` and `Flat.hash` have labels, positions, payloads and evidence
of their own (`Fin (length l)`, `List Digest`, a sum of labels). Code has one type of labels, and at
each the values of ground types. A presentation gives rules at the code's types from rules at their
own, stated once for every `Rules`. -/

section Along

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {L M : Type}
  {C Y N R E : L → Type} {C' Y' N' R' E' : M → Type}

/-- **A presentation of rules at other types.** `label` is total: labels that no commitment serves
go to a label of the rules with no commitment (`absent`), and have no commitment themselves. -/
structure Presentation (P : Opening.Rules prim C' Y' N' R' E') (read : ∀ l, Y l → N l → R l) where
  /-- The label of the rules at each label. -/
  label : L → M
  /-- The commitment of the rules at each commitment. -/
  com : ∀ l, C l → C' (label l)
  /-- The position of the rules at each position. -/
  position : ∀ l, N l → N' (label l)
  /-- The reply of the rules at each reply. -/
  reply : ∀ l, R l → R' (label l)
  /-- The evidence of the rules at each evidence. -/
  evidence : ∀ l, E l → E' (label l)
  /-- The payload at a label, from a payload of the rules at its image. -/
  back : ∀ l, Y' (label l) → Y l
  /-- Two declared commitments, each with its label, have two images. -/
  apart : Function.Injective fun entry : (l : L) × C l =>
    (⟨label entry.1, com entry.1 entry.2⟩ : (m : M) × C' m)
  /-- The image of the replies at each label is injective. -/
  replies : ∀ l, Function.Injective (reply l)
  /-- The image of the read of a payload taken back, at a position, is the rules' read of the
  payload at the image of the position. -/
  reads : ∀ l payload place,
    reply l (read l (back l payload) place) = P.read (label l) payload (position l place)

variable {P : Opening.Rules prim C' Y' N' R' E'} {read : ∀ l, Y l → N l → R l}
  (across : Presentation (C := C) (E := E) P read)

/-- An assertion at the other types as an assertion of the rules: each part at its image. -/
def Presentation.item (a : Opening.Assertion C N R E) : Opening.Assertion C' N' R' E' :=
  ⟨across.label a.1, across.com _ a.2.1, across.position _ a.2.2.1, across.reply _ a.2.2.2.1,
    across.evidence _ a.2.2.2.2⟩

open Classical in
/-- **The rules at the other types.** -/
noncomputable def Presentation.rules : Opening.Rules prim C Y N R E where
  read := read
  holding l := match P.holding (across.label l) with
    | .extracts extract => .extracts fun root log => across.back l (extract (across.com l root) log)
    | .binds => .binds
  check items := (fun
    | .pass => .pass
    | .fail verified => .fail (items.filter fun a => decide (across.item a ∈ verified))) <$>
      P.check (items.map across.item)

/-- Rules with no commitment, for the labels that nothing serves. -/
def absent (prim : OracleSpec.{0, 0} ι) :
    Opening.Rules prim (fun _ : Unit => Empty) (fun _ => Unit) (fun _ => Unit) (fun _ => Unit)
      (fun _ => Unit) where
  read _ _ _ := ()
  holding _ := .binds
  check _ := pure .pass

/-- The separate condition of the rules at the other types holds at an assertion where it holds at
its image: at every answer of the primitive, where the rules are separate at a test of assertions,
the rules at the other types are separate at the test of the images. -/
def Presentation.KeepsSeparate : Prop :=
  ∀ (answers : QueryImpl prim Id) (valid : Opening.Assertion C' N' R' E' → Prop),
    Opening.Separate P answers valid →
      Opening.Separate across.rules answers fun a => valid (across.item a)

/-- The honest opening of the rules at the other types passes where that of the rules passes: a
prover `A` at the other types opens the rules at the other types where a prover `A'` opens the
rules, whose commitment at the image of a payload (`payload`, taken back to the payload) is the
image of `A`'s commitment and of what `A` keeps (`kept`), and whose evidence at the image of a
position is the image of `A`'s evidence. -/
def Presentation.KeepsOpens : Prop :=
  ∀ (A : Opening.Prover prim C Y N E) (A' : Opening.Prover prim C' Y' N' E')
    (payload : ∀ l, Y l → Y' (across.label l)) (kept : ∀ l, A.Kept l → A'.Kept (across.label l)),
    (∀ l y, across.back l (payload l y) = y) →
    (∀ (answers : QueryImpl prim Id) l y,
      let made := (simulateQ answers (A.commit l y)).run
      (simulateQ answers (A'.commit _ (payload l y))).run = (across.com l made.1, kept l made.2)) →
    (∀ (answers : QueryImpl prim Id) l y k place,
      (simulateQ answers (A'.present _ (payload l y) (kept l k) (across.position l place))).run =
        across.evidence l (simulateQ answers (A.present l y k place)).run) →
    Opening.Opens P A' → Opening.Opens across.rules A

/-- **A bound of the commitment's game is a bound of it at the other types**, with no loss: every
error that bounds the game of the rules bounds the game of the rules at the other types, at the
tariff of each label's image. A declared commitment is asked as its image. -/
def Presentation.KeepsBound [DecidableEq L] [DecidableEq M] [∀ l, DecidableEq (C l)]
    [∀ m, DecidableEq (C' m)] : Prop :=
  ∀ (tariff : M → Nat) (count work : Nat) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (error : Budget → ENNReal),
    (P.game tariff count work world start classes).bounded error →
      (across.rules.game (fun l => tariff (across.label l)) count work world start
        classes).bounded error

end Along

/-! ## The payload as its own commitment -/

/-- The rules of `Clear.code`: the payload is extracted from the commitment, with no log. -/
def clearRules {ι L : Type} (prim : OracleSpec.{0, 0} ι) {Y N R : L → Type}
    [∀ l, DecidableEq (R l)] (read : ∀ l, Y l → N l → R l) :
    Opening.Rules prim Y Y N R (fun _ => Unit) where
  read := read
  holding _ := .extracts fun payload _ => payload
  check := Opening.checkEach fun a =>
    if read a.1 a.2.1 a.2.2.1 = a.2.2.2.1 then pure ⟨⟩ else failure

/-- The game of `clearRules` is bounded by zero at every tariff, count, work, world, start and
classes: no player wins it. -/
def ClearRules.Unbeaten {ι τ L : Type} (prim : OracleSpec.{0,
  0} ι) {Y N R : L → Type} [DecidableEq L]
    [∀ l, DecidableEq (Y l)] [∀ l, DecidableEq (R l)] (read : ∀ l, Y l → N l → R l) : Prop :=
  ∀ (tariff : L → Nat) (count work : Nat) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))),
    ((clearRules prim read).game tariff count work world start classes).bounded fun _ => 0

end QuodLibrary.Commitment

/-! ## The labels that no use serves

The rules at labels with no commitment, at any types of commitments and of evidence, and the prover
at them. The prover exists at the payloads that are committed (`SentOf`), for such a label has
none. -/

namespace QuodLibrary.Commitment

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec

/-- **Rules with no commitment**, at types of commitments that have no value: a read, a holding
that extracts from no commitment, and a check that passes. Their replies are those of the read, so
two replies of a label stay apart, as they cannot in the one reply of `absent`. -/
def unserved {ι L : Type} (prim : OracleSpec.{0, 0} ι) {C Y N R E : L → Type}
    (read : ∀ l, Y l → N l → R l) (noCom : ∀ l, C l → False) : Opening.Rules prim C Y N R E where
  read := read
  holding l := .extracts fun root => (noCom l root).elim
  check _ := pure .pass

/-- **The prover at labels with no payload**: it keeps nothing, and it commits and presents at no
payload, for there is none at any label. At a label with a payload there is no such prover, for a
commit is total and there is no commitment. -/
def unservedProver {ι L : Type} (prim : OracleSpec.{0, 0} ι) {C Y N E : L → Type}
    (none : ∀ l, Y l → False) : Opening.Prover prim C Y N E where
  Kept _ := Unit
  commit l payload := (none l payload).elim
  present l payload _ _ := (none l payload).elim

end QuodLibrary.Commitment

end
