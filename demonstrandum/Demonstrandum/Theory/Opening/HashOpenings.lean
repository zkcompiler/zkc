module

public import Demonstrandum.Theory.Opening.HashBound
public import Demonstrandum.Theory.Hash.Paths
public import Demonstrandum.Theory.Opening.Prover

/-!
# Hash openings of flat payloads and of binary trees at any length

Two hashes (`Hash`, in `Opening.HashRules`) open payloads, and each has its prover (`Prover`, in
`Opening.Prover`), its soundness (`Hash.Sound`) and its law of opening (`Opens`, in
`Opening.Prover`). An encoding (`Encoding`) puts the values of each label into one carrier with
a left inverse, so labels can share the carrier and values outside the image do no harm.

The flat hash (`Flat.hash`) commits a payload as the digest of its encoding (`Flat.prover`), and
its evidence is the payload itself. Its test asks the hash at the payload's encoding and passes
where the digest is the root and the payload reads as the reply. Its extraction (`Flat.extract`)
decodes the first entry of the log that answers the root. Each opening costs one query, a query
takes no digests, and the weight is one. In `Flat.sound`, a passed test logs its query, and an
entry that answers the root in a log whose answers are apart is that query, so the payload
extracted is the payload opened. In `Flat.opens`, the prover's openings pass.

The tree hash (`Tree.hash`) commits a vector of replies at a layout (`Tree.Layout`): a length
and a depth at each label, with the length at most two to the depth and no other condition on
the length; `Tree.layout` takes the least such depth. The vector is padded to the leaves of the
depth with the default leaf past the length (`Tree.padded`) and committed as the root of the
binary tree over them (`Tree.prover`, by `buildTree` in `Hash.Tree`). Its evidence is the
siblings along the path; the position and the reply come from the query and the reply, and the
test is the check of the path, its length included, at the position's slot among the leaves
(`Tree.Layout.slot`, and `checkOpening` in `Hash.Tree`). Each opening costs the depth and
one more query, and the weight is three. Extraction reads the leaf at the slot off the log
(`extractLeaves`, in `Hash.Tree`). `Tree.sound` follows from the path that a passed check
logs (`checkOpening_logged` and `extractLeaves_of_logged`, in `Hash.Paths`), and
`Tree.opens` from `checkOpening_passes` (in `Hash.Tree`).

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}


variable {Query Digest : Type}

/-- A typed injection into the hash input. A left inverse suffices, so domains
can be shared and values outside the image are harmless. -/
structure Encoding (Value : Label → Type) (Carrier : Type) where
  put : ∀ l, Value l → Carrier
  get : ∀ l, Carrier → Value l
  roundtrip : ∀ l x, get l (put l x) = x

namespace Flat

variable (Digest : Type) (encoding : Encoding Payload Query)
  (read : ∀ l, Payload l → Position l → Reply l)

/-- The prover of the flat hash: it commits a payload as the digest of its encoding, keeps
nothing, and gives the payload itself as evidence. -/
def prover : Prover (Query →ₒ Digest) (fun _ => Digest) Payload Position Payload where
  Kept := fun _ => Unit
  commit l payload := do
    let digest ← liftM ((Query →ₒ Digest).query (encoding.put l payload))
    pure (digest, ())
  present _ payload _ _ := pure payload

variable [DecidableEq Digest]

/-- The payload extracted at a root: the decoding of the first entry of the log that answers the
root, and the default where there is none. -/
def extract [∀ l, Inhabited (Payload l)] (l : Label) (root : Digest)
    (log : QueryLog (Query →ₒ Digest)) : Payload l :=
  (log.findSome? fun e => if e.2 = root then some (encoding.get l e.1) else none).getD default

variable [∀ l, DecidableEq (Reply l)] [∀ l, Inhabited (Payload l)]

/-- The flat hash: a test asks the hash at the encoding of the evidence and passes where the
digest is the root and the evidence reads as the reply. Each opening costs one query, and a
query takes no digests. -/
def hash : Hash Query Digest Payload Position Reply Payload where
  read := read
  extract := extract Digest encoding
  test a := do
    let digest ← OptionT.lift (liftM ((Query →ₒ Digest).query (encoding.put a.1 a.2.2.2.2)))
    if digest = a.2.1 ∧ read a.1 a.2.2.2.2 a.2.2.1 = a.2.2.2.1 then pure ⟨⟩ else failure
  tariff _ := 1
  children _ := []
  weight := 1

/-- The flat hash is sound: a passed test logs its query, and the payload extracted at the root
from a log whose answers are apart is the payload opened. -/
theorem sound [DecidableEq Query] [SampleableType Digest] :
    (hash Digest encoding read).Sound where
  children_le _ := le_rfl
  verify := by
    rintro ⟨l, root, pos, reply, payload⟩ before after result ran
    simp only [hash, OptionT.run_bind, Option.elimM, OptionT.run_lift, bind_assoc, pure_bind] at ran
    obtain ⟨digest, mid, ask, done⟩ := ran.bind
    obtain ⟨grow, inside⟩ := ask.query_logged
    rw [Option.elim_some] at done
    split at done
    · rename_i valid
      obtain ⟨rfl, rfl⟩ := Hashed.Runs.pure_eq (value := some (PUnit.unit : PUnit.{1})) done
      refine ⟨grow, ?_⟩
      intro _ full part larger apart within _ rooted
      obtain ⟨rfl, rfl⟩ := valid
      let pick := fun e : (q : Query) × Digest =>
        if e.2 = digest then some (encoding.get l e.1) else none
      have found : part.findSome? pick = some payload := by
        refine findSome?_of_agree pick payload ⟨encoding.put l payload, digest⟩ part
          (rooted _ (larger inside) rfl) (by simp [pick, encoding.roundtrip]) ?_
        rintro ⟨q, out⟩ member
        by_cases same : out = digest
        · subst out
          have eq : q = encoding.put l payload := apart _ (within member) _ (larger inside) rfl
          exact Or.inr (by simp [pick, eq, encoding.roundtrip])
        · exact Or.inl (by simp [pick, same])
      change read l payload pos = read l ((part.findSome? pick).getD default) pos
      rw [found]
      rfl
    · obtain ⟨rfl, rfl⟩ := Hashed.Runs.pure_eq (value := none) done
      exact ⟨grow, by simp⟩

/-- The openings of the flat prover pass the check of the flat hash. -/
theorem opens : Opens (hash Digest encoding read).rules (prover Digest encoding) := by
  intro answers items allIssued
  apply Hash.checkEach_pass
  intro a member
  obtain ⟨l, payload, p, rfl⟩ := allIssued a member
  simp [honestAssertion, Prover.save, prover, Hash.rules, hash, OptionT.run_bind, Option.elimM]

end Flat

namespace Tree

variable {Leaf : Type} (Digest : Type) (encoding : Encoding Reply Leaf)

/-- No positivity or power-of-two restriction on the logical length. -/
structure Layout (Label : Type) where
  length : Label → Nat
  depth : Label → Nat
  fits : ∀ l, length l ≤ 2 ^ depth l

/-- The layout at the given lengths, with the least depth that holds each length. -/
def layout (length : Label → Nat) : Layout Label where
  length := length
  depth := fun l => Nat.clog 2 (length l)
  fits := fun l => Nat.le_pow_clog (by decide) _

variable (L : Layout Label)

/-- A position at a label: an index below the label's length. -/
abbrev Layout.Index (l : Label) := Fin (L.length l)
/-- A vector of replies at a label: a reply at each position. -/
abbrev Layout.Vector (Reply : Label → Type) (l : Label) := L.Index l → Reply l

/-- The leaf of the tree at a position, among the leaves of the label's depth. -/
def Layout.slot (l : Label) (p : L.Index l) : Fin (2 ^ L.depth l) :=
  ⟨p.val, p.isLt.trans_le (L.fits l)⟩

variable [Inhabited Leaf]

/-- The leaves of a vector: the encoding of the reply at each position, and the default leaf
past the length. -/
def padded (l : Label) (v : L.Vector Reply l) (i : Fin (2 ^ L.depth l)) : Leaf :=
  if h : i.val < L.length l then encoding.put l (v ⟨i.val, h⟩) else default

/-- Evidence contains only siblings. Position and answer come from the query
and the reply. The length check is part of verification. -/
def prover : Prover (TreeHash Leaf Digest) (fun _ => Digest) (L.Vector Reply) L.Index
    (fun _ => List Digest) where
  Kept l := DigestTree Digest (L.depth l)
  commit l v := (fun tree => (tree.digest, tree)) <$> buildTree (L.depth l) (padded encoding L l v)
  present _ _ tree p := pure (tree.siblings p.val)

variable [DecidableEq Digest]

/-- The tree hash: a test checks the path of siblings from the encoded reply to the root at the
position's slot (`checkOpening`). Each opening costs the depth and one more query, and
extraction reads the leaf at the slot off the log (`extractLeaves`). -/
def hash : Hash (Leaf ⊕ Digest × Digest) Digest (L.Vector Reply) L.Index Reply
    (fun _ => List Digest) where
  read _ v p := v p
  extract l root log p := encoding.get l (extractLeaves log (L.depth l) root (L.slot l p))
  test a :=
    checkOpening (OpeningFormat.self Leaf Digest) (L.depth a.1) a.2.1
      ⟨a.2.2.1.val, encoding.put a.1 a.2.2.2.1, a.2.2.2.2⟩
  tariff l := L.depth l + 1
  children := treeChildren
  weight := 3

/-- The tree hash is sound: a passed check logs its path, and the leaf extracted at the root at
the position's slot is the encoding of the reply opened. -/
theorem sound [DecidableEq Leaf] [SampleableType Digest] :
    (hash Digest encoding L).Sound where
  children_le q := by cases q <;> simp [hash, treeChildren]
  verify := by
    rintro ⟨l, root, pos, reply, siblings⟩ before after result ran
    change Hashed.Runs (checkOpening (OpeningFormat.self Leaf Digest) (L.depth l)
      root ⟨pos.val, encoding.put l reply, siblings⟩).run before result after at ran
    obtain ⟨grows, logged⟩ := checkOpening_logged ran
    refine ⟨grows, ?_⟩
    intro ok full part larger apart within closed rooted
    obtain ⟨opening, found, _, length, path⟩ := logged ok
    cases found
    have loggedFull := path.mono larger
    have extracted (depth : Nat) (index : Fin (2 ^ depth)) (same : siblings.length = depth)
        (onPath : PathLogged full (encoding.put l reply) siblings index.val root) :
        extractLeaves part depth root index = encoding.put l reply := by
      subst depth
      exact extractLeaves_of_logged apart part within
        (fun _ _ _ node entry inFull child =>
          closed _ node entry inFull (by simpa [hash, treeChildren] using child))
        index.isLt onPath rooted
    change reply = encoding.get l (extractLeaves part (L.depth l) root (L.slot l pos))
    rw [extracted _ _ length loggedFull, encoding.roundtrip]

/-- The openings of the tree prover pass the check of the tree hash. -/
theorem opens : Opens (hash Digest encoding L).rules (prover Digest encoding L) := by
  intro answers items allIssued
  apply Hash.checkEach_pass
  intro a member
  obtain ⟨l, v, p, rfl⟩ := allIssued a member
  have inside : p.val < 2 ^ L.depth l := (L.slot l p).isLt
  have valid := checkOpening_passes answers (OpeningFormat.self Leaf Digest) (L.depth l)
    (padded encoding L l v) p.val inside
  have leaf : leafAt (padded encoding L l v) p.val = encoding.put l (v p) := by
    simp [leafAt, inside, padded, p.isLt]
  rw [leaf] at valid
  simp only [honestAssertion, Prover.save, prover, hash, simulateQ_pure, simulateQ_map, Id.run_map]
  exact valid

end Tree

end

end Demonstrandum.Opening
