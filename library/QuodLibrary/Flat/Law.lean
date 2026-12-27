module

public import QuodLibrary.Digest.Law
public import QuodLibrary.Flat.Prover.Datum
public import QuodLibrary.HashTree.Check
public import QuodLibrary.Commitment.Interfaces
public import QuodLibrary.Commitment.Prover.Law
public import Demonstrandum.Semantics.Function

/-!
# The flat hash's check is the decision of its validity

**The meaning of the flat code's check under fixed functions is the decision of `valid`**
(`flatCheck_law`). At a declared kind, with the vocabulary of the flat code holding, the functions
of a digest applied so (`QuodLibrary.Digest.Packs`) and the hash of a payload, asked at bytes,
giving the answers at the bytes, the check at the setup, a root as it is said, an index, an answer
and a payload decides `valid`, which holds exactly where the hash of the payload written in the
profile's format is the root and the kind's read of the payload at the index is the answer.

The code of the check is related to itself at its five inputs (`check_related`). The core's equality
at the family of a type is the decision of equality of two values (`compare`), its conjunction is
that of two Booleans (`both`), and its write is the bytes that the format writes of a value at the
profile (`write`). An operation performed at an environment is the operation asked at its values
(`sends`). The payload and answer types of a declared kind, evaluated at the naturals, are those of
its label (`typesOf`).

**The meaning of the code's commit under fixed functions is the hash of the payload, as it is said,
with nothing kept** (`flatCommit_law`), and **the meaning of its present is the payload**
(`flatPresent`), which asks nothing.

SKELETON: real.
-/

@[expose] public section

/-! ## The code of the check, and the core's equality, conjunction and write at a kind's types -/

namespace QuodLibrary.Flat

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open Quod.Datum.Binders
open QuodLibrary.Digest (noStatics)
open QuodLibrary.HashTree (emptyEnv)

variable {v : Vocabulary} {I : Interpretation v} {kind : KindDecl} {ns : List Nat}

/-- The code of the check is related to itself at the payload, the answer, the index, the root and
the setup. -/
theorem check_related {A : Type} (use : Key) (profile width : Nat) (kind : KindDecl) (setup root
  pos r x : A) :
    Code.Related [x,r,pos,root,setup] (checkCode use profile width kind 1 2 3 4)
      (checkCode use profile width kind root pos r x) := by
  unfold checkCode hashCode
  repeat (first | intro _ | exact rfl | constructor)

/-- At two values of a ground type, encoded, the core's equality at the family of a type that
evaluates to the ground type at the naturals is the decision of their equality. -/
theorem compare (I : Interpretation v) (type : Ty) (ns : List Nat)
    {t : GroundTy} (same : type.eval ns [] [] = t) (x y : El I.carrier t) :
    I.apply Core.dataEq.key ⟨[],[Ty.family ns [] [] type]⟩
      [encode I.carrier t x,encode I.carrier t y] =
        .ok (.bool (@decide (x = y) (El.decEq I.carrier I.equal t x y))) := by
  subst t
  exact I.apply_encodeAll Core.dataEq.key Core.dataEq (dataEq I.carrier I.equal) rfl
    ⟨[],[Ty.family ns [] [] type]⟩ rfl (x,y,())

/-- The core's conjunction at two Booleans is the conjunction of the two. -/
theorem both (I : Interpretation v) (x y : Bool) :
    I.apply Core.boolAnd.key ⟨[],[]⟩ [.bool x,.bool y] = .ok (.bool (x && y)) :=
  I.apply_encodeAll Core.boolAnd.key Core.boolAnd (boolAnd I.carrier) rfl
    ⟨[],[]⟩ rfl (x,y,())

/-- At a value of a ground type, encoded, the core's write at the family of a type that evaluates to
the ground type at the naturals is the bytes that the format writes of the value at the profile. -/
theorem write (I : Interpretation v) (profile : Nat) (type : Ty) (ns : List Nat)
    {t : GroundTy} (same : type.eval ns [] [] = t) (x : El I.carrier t) :
    I.apply Core.formatWrite.key ⟨[profile],[Ty.family ns [] [] type]⟩ [encode I.carrier t x] =
      .ok (.bytes ⟨(writeValue I.formats profile t x).toArray⟩) := by
  subst t
  exact I.apply_formatWrite profile (Ty.family ns [] [] type) x

/-- An operation performed at an environment, at the naturals and no static arguments, is the
operation asked at the values (`askAt`). -/
theorem sends (env : Environment I) (ns : List Nat) (k : OperationKey)
    (args : List (Val I.carrier)) :
    performAt I env ns [] k noStatics args = askAt I k args := rfl

/-- The payload and answer types of a declared kind, evaluated at the naturals, are the payload and
answer types of the kind's label at the naturals. -/
theorem typesOf (declared : v.kind? kind.key = some kind) :
    kind.payload.eval ns [] [] = OracleLabel.payload v ⟨kind.key,ns,[]⟩ ∧
    kind.answer.eval ns [] [] = OracleLabel.answer v ⟨kind.key,ns,[]⟩ := by
  simp only [OracleLabel.payload,OracleLabel.answer,declared]
  exact ⟨rfl,rfl⟩


end QuodLibrary.Flat

/-! ## The meaning of the flat check -/

namespace QuodLibrary.Flat

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open Quod.Datum.Binders
open QuodLibrary.Digest (D Packs digestType equal noStatics)

variable {v : Vocabulary} (I : Interpretation v)

/-- **The meaning of the flat code's check under fixed functions is the decision of `valid`.** At a
declared kind, where the hash of the payload asked at bytes gives `answers` at the bytes (`hashes`),
the vocabulary of the flat code holds (`holds`) and the functions of a digest pack it and unpack it
(`packs`), the meaning of the check at the naturals, at the setup, a root as it is said, an index,
an answer and a payload, is the decision of `valid`, where `valid` holds exactly where the hash of
the payload written in the profile's format is the root and the kind's read of the payload at the
index is the answer (`means`). -/
theorem flatCheck_law (use : Key) (profile width : Nat) (types : List TypeDecl)
    (functions : List FunctionDecl) (kind : KindDecl) (declared : v.kind? kind.key = some kind)
    (fixed) (answers : List UInt8 → D I width)
    (hashes : ∀ bytes : ByteArray, simulateQ (fixedAll I fixed)
      (askAt I (Flat.payloadHash use width).key [.bytes bytes]) =
        some (encode I.carrier (digestType width) (answers bytes.data.toList)))
    (holds : v.holds (Flat.code use profile width types functions kind).vocabulary = true)
    (packs : Packs I (names use) width) (naturals : List Nat) (root : D I width)
    (index : QueryPosition I ⟨kind.key, naturals, []⟩) (answer : AnswerOf I ⟨kind.key, naturals,
      []⟩)
    (payload : PayloadOf I ⟨kind.key, naturals, []⟩) (valid : Prop) [Decidable valid]
    (means : valid ↔ answers (writeValue I.formats profile _ payload) = root ∧
      I.read _ payload index = answer) :
    simulateQ (fixedAll I fixed)
        (meaning I (Flat.code use profile width types functions kind).check naturals
          [.tuple [], packs.written root, encode I.carrier _ index.val,
            encode I.carrier _ answer,
            encode I.carrier _ payload]) =
      some (.bool (decide valid)) := by
  have counted : naturals.length = kind.statics.naturals :=
    (OracleLabel.readable (label := ⟨kind.key,naturals,[]⟩) declared index.property).count
  have ty := Flat.typesOf (ns := naturals) declared
  have reads := Keeper.read_call (HashTree.emptyEnv I) rfl kind declared (l :=
    ⟨kind.key,naturals,[]⟩)
    rfl rfl counted payload index
  have pre := Flat.write I profile kind.payload naturals ty.1 payload
  have eq := Flat.compare I kind.answer naturals ty.2 (I.read _ payload index) answer
  dsimp only [Flat.code] at holds ⊢
  rw [HashTree.interpret holds counted _ rfl]
  have related := Flat.check_related use profile width kind (Val.tuple [] : Val I.carrier)
    (packs.written root) (encode I.carrier _ index.val)
    (encode I.carrier _ answer) (encode I.carrier _ payload)
  erw [Code.adequate_body I (HashTree.emptyEnv I) naturals related []]
  simp only [Expression.value, Except.bind,
    show (HashTree.emptyEnv I).families = [] from rfl] at reads
  simp only [Flat.checkCode,Flat.hashCode,Code.run_compute,Expression.value,List.mapM_cons,
    List.mapM_nil,except_pure_ok,sized_literal,except_bind_ok,Except.bind,List.map,
    show (HashTree.emptyEnv I).families = [] from rfl,pre,orEnd,pure_bind,Code.run_op,
    Flat.sends]
  erw [simulateQ_bind,hashes]
  simp only [Option.bind_eq_bind,Option.bind_some,packs.packed,packs.compared,equal,reads,
    pure_bind,eq,noStatics,Code.run_ret,List.mapM_nil,except_pure_ok,List.map_nil,Flat.both,
    simulateQ_pure]
  simp
  apply Bool.eq_iff_iff.mpr
  simp [means]

/-- The code of the commit is related to itself at the payload and the setup. -/
private theorem commit_related {A : Type} (use : Key) (profile width : Nat) (kind : KindDecl)
    (setup payload : A) :
    Code.Related [payload, setup] (commitCode use profile width kind 1)
      (commitCode use profile width kind payload) := by
  unfold commitCode hashCode
  repeat (first | intro _ | exact rfl | constructor)

/-- **The meaning of the flat code's commit under fixed functions is the hash of the payload, as it
is said, with nothing kept.** At a declared kind and as many naturals as it takes, where the hash
asked at bytes gives `answers` at the bytes (`hashes`), the commit at the setup and a payload gives
the answer at the payload written in the profile's format, and the empty tuple. -/
theorem flatCommit_law (use : Key) (profile width : Nat) (types : List TypeDecl)
    (functions : List FunctionDecl) (kind : KindDecl) (declared : v.kind? kind.key = some kind)
    (fixed) (answers : List UInt8 → D I width)
    (hashes : ∀ bytes : ByteArray, simulateQ (fixedAll I fixed)
      (askAt I (Flat.payloadHash use width).key [.bytes bytes]) =
        some (encode I.carrier (digestType width) (answers bytes.data.toList)))
    (holds : v.holds (Flat.code use profile width types functions kind).vocabulary = true)
    (packs : Packs I (names use) width)
    (naturals : List Nat) (counted : naturals.length = kind.statics.naturals)
    (payload : PayloadOf I ⟨kind.key, naturals, []⟩) :
    simulateQ (fixedAll I fixed)
        (meaning I (Flat.committing use profile width types functions kind).commit naturals
          [.tuple [], encode I.carrier _ payload]) =
      some (.tuple [packs.written (answers (writeValue I.formats profile _ payload)),
        .tuple []]) := by
  have ty := Flat.typesOf (ns := naturals) declared
  have pre := Flat.write I profile kind.payload naturals ty.1 payload
  dsimp only [Flat.code] at holds
  dsimp only [Flat.committing]
  rw [HashTree.interpret holds counted _ rfl]
  have related := Flat.commit_related use profile width kind (Val.tuple [] : Val I.carrier)
    (encode I.carrier _ payload)
  erw [Code.adequate_body I (HashTree.emptyEnv I) naturals related []]
  simp only [Flat.commitCode, Flat.hashCode, Code.run_compute, Expression.value, List.mapM_cons,
    List.mapM_nil, except_pure_ok, sized_literal, except_bind_ok, Except.bind, List.map,
    show (HashTree.emptyEnv I).families = [] from rfl, pre, orEnd, pure_bind, Code.run_op,
    Flat.sends]
  erw [simulateQ_bind, hashes]
  simp only [Option.bind_eq_bind, Option.bind_some, packs.packed, noStatics, pure_bind,
    List.mapM_nil, except_pure_ok, List.map_nil, Code.run_ret, simulateQ_pure]
  rfl

/-- **The meaning of the flat code's present is the payload**, at as many naturals as the kind
takes: the evidence of the flat hash is the payload itself, and nothing is asked. -/
theorem flatPresent (use : Key) (profile width : Nat) (types : List TypeDecl)
    (functions : List FunctionDecl) (kind : KindDecl)
    (holds : v.holds (Flat.code use profile width types functions kind).vocabulary = true)
    (naturals : List Nat) (counted : naturals.length = kind.statics.naturals)
    (setup payload kept index : Val I.carrier) :
    meaning I (Flat.committing use profile width types functions kind).present naturals
        [setup, payload, kept, index] = pure payload := by
  dsimp only [Flat.code] at holds
  dsimp only [Flat.committing]
  rw [HashTree.interpret holds counted _ rfl]
  have related : Code.Related [index, kept, payload, setup] (Code.ret 1) (Code.ret payload) := by
    repeat (first | exact rfl | constructor)
  erw [Code.adequate_body I (HashTree.emptyEnv I) naturals related []]
  rfl

end QuodLibrary.Flat

end
