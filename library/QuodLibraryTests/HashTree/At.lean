module

public import QuodLibraryTests.Commitment.Labels
public import QuodLibrary.Commitment.Presentation
public import QuodLibrary.HashTree.Port
public import DemonstrandumTests.Theory.Opening.Repeated
public import DemonstrandumTests.Support.KernelRfl

/-! The tree of the stage as rules of the theory. The rules `target` are the theory's tree hash at
three entries and the depth two, beside rules with no commitment at the code's labels. The
presentation `across` carries the code's labels, commitments, positions, replies and evidence to
those of `target`, and gives the rules `provider`, whose read is the stage's read (`reads`) and
whose holding extracts at every label (`extracts`). The prover `prover` keeps the whole tree and
presents its siblings, the leaf's first (`wireSiblings`); it opens the rules (`opens`), and the
rules are separate at the condition `valid` (`separate`). At fixed functions of the tree's two
hashes (`fixedAt`), an operation of the interaction has no answer (`quiet`), and the two hashes,
asked as operations, give the theory's answers (`agrees`). The test functions are `functions`. -/

@[expose] public section

/-! ## Presenting the depth two hash with typed positions and two wire siblings -/

namespace QuodLibraryTests.Commitment.Premises.Tree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open scoped Classical

/-- The grounds of the use of the tree. -/
abbrev g := groundsOf Run.uses
/-- A payload committed at a label, at the grounds of the tree. -/
abbrev Sent := SentOf J g
/-- A commitment at a label, at the grounds of the tree. -/
abbrev Com := ComOf J g
/-- The evidence at a label, at the grounds of the tree. -/
abbrev Evidence := EvidenceOf J g
/-- An occurrence at the grounds of the tree. -/
abbrev Item := Occurrence J g

/-- The primitive of the tree: the hash of a leaf at bytes and of a node at two digests. -/
abbrev prim := TreeHash (List UInt8) Word
/-- The primitive of the tree beside the empty primitive. -/
abbrev family := prim + []ₒ

/-- The layout of the tree at its one label: the length three and the depth two. -/
def layout : Opening.Tree.Layout Unit := ⟨fun _ => 3, fun _ => 2, fun _ => by decide⟩

/-- Naturals as leaves: a natural written in the stage's format at the profile 0, and the chunk read
back as a natural, zero where it reads as none. -/
def encoding : Opening.Encoding (fun _ : Unit => Nat) (List UInt8) where
  put _ n := writeValue J.formats 0 .nat n
  get _ bytes := (chunkReader J 0 .nat bytes).getD (0 : Nat)
  roundtrip _ n := congrArg (fun x : Option Nat => x.getD 0) (chunk_back back_nat n)

/-- The theory's tree hash at one-byte digests, `encoding` and `layout`. -/
noncomputable abbrev hash := Opening.Tree.hash Word encoding layout
/-- The rules with no commitment at the code's labels, over the empty primitive, with no payload at
any label. -/
abbrev missing := unserved []ₒ (L := OracleLabel) (Y := fun _ => Empty)
  (N := QueryPosition J) (R := AnswerOf J) (fun _ y => nomatch y)
/-- The rules of the tree: the rules of `hash` and `missing`, each over its own primitive, side by
side. -/
noncomputable abbrev target := hash.rules.separate missing

/-- The labels of `target`: the one label of the tree, and the code's labels. -/
abbrev Label := Unit ⊕ OracleLabel
/-- The commitment of `target` at a label: a digest at the tree, and none at a code's label. -/
abbrev Root := Sum.elim (fun _ : Unit => Word) (fun _ : OracleLabel => Empty)
/-- The position of `target` at a label: an index of the layout at the tree, and the code's position
at a code's label. -/
abbrev Position := Sum.elim layout.Index (QueryPosition J)
/-- The reply of `target` at a label: a natural at the tree, and the code's answer at a code's
label. -/
abbrev Reply := Sum.elim (fun _ : Unit => Nat) (AnswerOf J)
/-- The evidence of `target` at a label: a list of digests at the tree, and none at a code's
label. -/
abbrev Opening := Sum.elim (fun _ : Unit => List Word) (fun _ : OracleLabel => Empty)
/-- The payload of `target` at a label: a vector at the tree, and none at a code's label. -/
abbrev Payload := Sum.elim (fun _ : Unit => Vector) (fun _ : OracleLabel => Empty)

/-- The label of `target` at a code's label: the tree at the label served, and the label itself at
any other. -/
def tag (l : OracleLabel) : Label := if l = served then .inl () else .inr l

/-- A commitment at a label as the commitment at its tag: the digest itself. -/
def root (l : OracleLabel) (c : Com l) : Root (tag l) := by
  obtain rfl := at_served c
  exact c

/-- A position at a label as the position at its tag: the index of the position. -/
def position (l : OracleLabel) (p : QueryPosition J l) : Position (tag l) := by
  obtain rfl := query_label l p
  exact p.val

/-- The replies at a label and those at its tag, as an equivalence: the identity. -/
def convertReply (l : OracleLabel) : AnswerOf J l ≃ Reply (tag l) := by
  by_cases h : l = served
  · subst l; exact Equiv.refl _
  · rw [tag, ite_eq_right h]; exact Equiv.refl _

/-- Two siblings as a list, the second first. -/
def reversePair (siblings : Fin 2 → Word) : List Word := [siblings 1, siblings 0]

/-- The evidence at a label as the evidence at its tag: the two siblings, the second first. -/
def evidence (l : OracleLabel) (e : Evidence l) : Opening (tag l) := by
  obtain rfl := evidence_label e
  exact reversePair e

/-- A payload at the tag of a label as a payload committed at the label: the vector at the label
served; there is no payload at any other. -/
def toSent (l : OracleLabel) : Payload (tag l) → Sent l := by
  by_cases h : l = served
  · subst l; exact fun v => ⟨v, rfl⟩
  · rw [tag, ite_eq_right h]; exact fun y => nomatch y

/-- Two declared commitments, each with its label, have two images at their tags. -/
theorem apart : Function.Injective fun a : (l : OracleLabel) × Com l =>
    (⟨tag a.1, root a.1 a.2⟩ : (k : Label) × Root k) := by
  rintro ⟨l, c⟩ ⟨k, d⟩ same
  obtain rfl := at_served c
  obtain rfl := at_served d
  exact congrArg (Sigma.mk served) (show c = d from eq_of_heq (Sigma.mk.inj_iff.mp same).2)

/-- The presentation of the tree in `target`: each label at its tag, and each commitment, position,
reply, evidence and payload at its image there. -/
noncomputable def across : Presentation (C := Com) (E := Evidence) target (readSent Run.uses) where
  label := tag
  com := root
  position := position
  reply l := convertReply l
  evidence := evidence
  back := toSent
  apart := apart
  replies l := (convertReply l).injective
  reads l y p := by
    obtain rfl := query_label l p
    exact vector_read y p

/-- The rules of the tree at the code's labels and types, from `across`. -/
noncomputable abbrev provider := across.rules

/-- The read of `provider` at a committed payload and a position is the interpretation's read of the
payload. -/
theorem reads (l : OracleLabel) (y : Sent l) (p : QueryPosition J l) :
    provider.read l y p = J.read l y.val p := rfl

/-- At every label the holding of `provider` extracts. -/
theorem extracting (l : OracleLabel) :
    ∃ extract, provider.holding l = .extracts extract := by
  have every (k : Label) : ∃ extract, target.holding k = .extracts extract := by
    cases k <;> exact ⟨_, rfl⟩
  obtain ⟨extract, eq⟩ := every (across.label l)
  dsimp only [provider, Presentation.rules]
  rw [eq]
  exact ⟨_, rfl⟩

/-- The extraction of `provider` at a label. -/
noncomputable def extract (l : OracleLabel) := (extracting l).choose

/-- At every label the holding of `provider` extracts by `extract`. -/
theorem extracts (l : OracleLabel) : provider.holding l = .extracts (extract l) :=
  (extracting l).choose_spec

/-- A tree of one-byte digests of the depth two. -/
abbrev Full := DigestTree Word 2
/-- The two siblings of an opening. -/
abbrev Siblings := Fin 2 → Word

/-- The theory's prover of the tree at `encoding` and `layout`. -/
abbrev baseProver := Opening.Tree.prover Word encoding layout
/-- The prover at the code's labels, where there is no payload. -/
abbrev missingProver := unservedProver []ₒ (L := OracleLabel) (Y := fun _ => Empty)
  (N := QueryPosition J) fun _ y => nomatch y
/-- The provers `baseProver` and `missingProver`, each over its own primitive, side by side. -/
abbrev honest := baseProver.separate missingProver

/-- The provers side by side open the rules `target`. -/
theorem honest_opens : Opening.Opens target honest := by
  refine DemonstrandumTests.Theory.Opening.separate_opens _ _
    (Opening.Tree.opens Word encoding layout) ?_
  intro _ items _
  rfl

/-- The siblings of a tree at a position, the leaf's first: the siblings from the root down, turned
round. -/
def wireSiblings (tree : Full) (p : Fin 3) : Siblings :=
  fun i => (tree.siblings p.val)[1 - i.val]?.getD (fun _ => 0)

/-- The tree with the root `top`, the nodes `x` and `y`, and the leaves `a`, `b`, `c` and `d`. -/
def built (top x y a b c d : Word) : Full :=
  .node top (.node x (.leaf a) (.leaf b)) (.node y (.leaf c) (.leaf d))

/-- A property of every built tree holds of every tree. -/
theorem all_trees {goal : Full → Prop}
    (all : ∀ top x y a b c d, goal (built top x y a b c d)) (tree : Full) : goal tree := by
  cases tree
  rename_i left right
  cases left
  rename_i a b
  cases right
  rename_i c d
  cases a
  cases b
  cases c
  cases d
  apply all

/-- The siblings of a tree at a position, from the root down, are `wireSiblings`, the second
first. -/
theorem reverse_siblings (tree : Full) (p : Fin 3) :
    tree.siblings p.val = reversePair (wireSiblings tree p) := by
  induction tree using all_trees
  fin_cases p <;> rfl

/-- The prover of the tree at the code's types: it keeps the whole tree, commits a vector as
`baseProver` does, and presents `wireSiblings`. -/
def prover : Opening.Prover family Com Sent (QueryPosition J) Evidence where
  Kept _ := Full
  commit l y := by
    obtain rfl := sent_label y
    exact liftComp (baseProver.commit () y.val) family
  present l y k p := by
    obtain rfl := sent_label y
    exact pure (wireSiblings k p.val)

/-- A payload committed at a label as the payload at its tag: the vector. -/
def payload (l : OracleLabel) (y : Sent l) : Payload (tag l) := by
  obtain rfl := sent_label y
  exact y.val

/-- What the prover keeps at a label: the saved tree at the label served, and nothing at any other
label. -/
def keep (l : OracleLabel) (k : Full) : honest.Kept (tag l) := by
  by_cases h : l = served
  · subst l; exact k
  · rw [tag, ite_eq_right h]; exact ()

/-- **The prover opens the rules of the tree**: its openings pass the check of `provider`. -/
theorem opens : Opening.Opens provider prover := by
  refine across.opens prover honest payload keep ?_ ?_ ?_ honest_opens
  · intro l y
    obtain rfl := sent_label y
    rfl
  · intro _ l y
    obtain rfl := sent_label y
    rfl
  · intro answers l y k p
    obtain rfl := sent_label y
    exact reverse_siblings k p.val

/-- The answers of the tree's primitive in answers of `family`. -/
def underlying (answers : QueryImpl family Id) : QueryImpl prim Id :=
  restrictAnswers answers

/-- Whether the test of `hash` at an occurrence passes at the answers of the tree's primitive in
`answers`. -/
def passes (answers : QueryImpl family Id) :=
  fun a => (simulateQ (underlying answers) (hash.test a).run).run = some ⟨⟩

/-- An occurrence is valid at answers where its image in `target` passes the test of its side:
`passes` at the tree, and any at a code's label. -/
noncomputable def valid (answers : QueryImpl family Id) (a : Item) :=
  Opening.sideTest (passes answers) (fun _ => True) (across.item a)

/-- **The rules of the tree are separate**: at any answers, the check of `provider` passes exactly
where every occurrence is `valid`. -/
theorem separate (answers : QueryImpl family Id) :
    Opening.Separate provider answers (valid answers) := by
  apply across.separate answers (Opening.sideTest (passes answers) (fun _ => True))
  apply Opening.Separate.sum
  · intro items
    simp only [Opening.Rules.extend, simulateQ_liftComp_restrict]
    exact hash.separate (underlying answers) items
  · intro items
    exact iff_of_true rfl (fun _ _ => trivial)

end QuodLibraryTests.Commitment.Premises.Tree

/-! ## The tree's two hashes at fixed functions -/

namespace QuodLibraryTests.Commitment.Premises.Tree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibraryTests.VectorStage (byteSum digestOf)

/-- The keys of the tree's two hashes at the use of the stage and the width 1. -/
abbrev hashKeys := [(HashTree.leafHash vectorUse 1).key, (HashTree.nodeHash vectorUse 1).key]

/-- What the tree's hash is asked at, as an input: the bytes of a leaf as a list, or two digests. -/
def asInput : QuodLibrary.HashTree.Asked 1 → Input
  | .inl bytes => .inl bytes.data.toList
  | .inr pair => .inr pair

/-- The tree's two hashes as one random function at `Input`: an operation of `hashKeys` is asked at
the input that the library's projection of the tree gives, by `asInput`. -/
def port : Ideal.Port J hashKeys Input Word where
  project op :=
    let asked :=
      (QuodLibrary.HashTree.treePort J (use := vectorUse) (width := 1) rfl rfl).project op
    ⟨asInput asked.val, asked.property⟩

/-- The fixed functions at answers of the tree's primitive: at an operation of `hashKeys`, the
answer at its input; none at any other operation. -/
def fixedAt (answers : QueryImpl prim Id) (op : Operation J) :
    Option (El J.carrier op.reply) :=
  if h : within hashKeys op = true then
    let q := port.project ⟨op, h⟩
    some (cast q.property (answers q.val))
  else none

/-- The hash of a leaf at bytes, as an operation of the tree installed. -/
abbrev leaf (bytes : ByteArray) := QuodLibrary.HashTree.leafAt J tree_installed.leafAdmitted bytes
/-- The hash of a node at two digests, as an operation of the tree installed. -/
abbrev node (a b : Word) := QuodLibrary.HashTree.nodeAt J tree_installed.nodeAdmitted a b

variable (answers : QueryImpl prim Id)

/-- The fixed functions give nothing at an operation of the interaction. -/
theorem quiet (op : Operation J) (is : Core.isInteraction op.declaration.key = true) :
    fixedAt answers op = none := by
  unfold fixedAt
  split
  · rename_i h
    simp only [within, List.contains_iff_mem, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with h | h <;> rw [h] at is <;> cases is
  · rfl

/-- At the hash of a leaf, the fixed functions give the answer at the bytes as a list. -/
theorem onLeaf (bytes : ByteArray) :
    fixedAt answers (leaf bytes) = some (answers (.inl bytes.data.toList)) := by kernel_rfl

/-- At the hash of a node, the fixed functions give the answer at the two digests. -/
theorem onNode (a b : Word) :
    fixedAt answers (node a b) = some (answers (.inr (a, b))) := by kernel_rfl

/-- **The fixed functions are the theory's answers**: the two hashes, asked as operations at values,
give the answers, written. -/
theorem agrees : TreeAnswers J vectorUse 1 (HashTree.digestType 1) (fixedAt answers) answers where
  type := rfl
  leaf bytes := by
    unfold askAt
    rw [QuodLibrary.HashTree.ofValues_leaf tree_installed]
    kernel_rfl
  node a b := by
    unfold askAt
    rw [QuodLibrary.HashTree.ofValues_node tree_installed]
    kernel_rfl

/-- The test functions of the tree's primitive: of a leaf, one more than the sum of its bytes; of a
node, three times the left byte, the right byte and seven; each modulo 256. -/
def functions : QueryImpl prim Id := ⟨fun
  | .inl bytes => digestOf (byteSum 1 bytes)
  | .inr (a,b) => digestOf (3 * (a 0).val + (b 0).val + 7)⟩

/-- Answers of `family` from answers of the tree's primitive: those answers at the left, and no
query at the empty right. -/
def extend (f : QueryImpl prim Id) : QueryImpl family Id := ⟨fun
  | .inl x => f x
  | .inr q => nomatch q⟩

/-- The answers of `family` at the test functions. -/
abbrev worldAt := extend functions
/-- The fixed functions at the test functions. -/
abbrev fixed := fixedAt functions

/-- The answers of the tree's primitive in `worldAt` are the test functions. -/
theorem presented : underlying worldAt = functions := rfl

/-- At the bytes of a natural, the test functions give the stage's fixed hash of the leaf at those
bytes. -/
theorem port_leaf (n : Nat) : functions (.inl (encoding.put () n)) =
    QuodLibraryTests.VectorStage.fixedHash (.inl ⟨(encoding.put () n).toArray⟩) := by
  change digestOf (byteSum _ _) = digestOf (byteSum _ (encoding.put () n).toArray.toList)
  rw [List.toList_toArray]

/-- At two digests, the test functions give the stage's fixed hash of the node at them. -/
theorem port_node (a b : Word) : functions (.inr (a,b)) =
    QuodLibraryTests.VectorStage.fixedHash (.inr (a,b)) := rfl

end QuodLibraryTests.Commitment.Premises.Tree

end
