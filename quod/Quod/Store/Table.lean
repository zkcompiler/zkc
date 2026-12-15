module

public import Quod.Store.Binding
public import Quod.Datum.Check.Code
import Std.Data.HashMap.Lemmas

/-!
# Checking a store in dependency order

Use one table for open declarations and their instances. Each entry records the
proofs needed by its parents. Missing results during a completed walk indicate a
cycle. A reference to the wrong kind of item is a separate error.

Keep the order and leading arguments of every edge. The recursive checks of
dependencies are recovered from their certificates. For a description this includes
every protocol slot, before any choice of roles. Definitions and packages have no
such slots.

A package that makes handles is bound like any other, and code in hand that holds it is checked
code. A description is not bound where a filler of its slots or of its packages makes a
handle: the check of a description in hand asks that none does
(`ResolvedDescription.checked`), and the binding is refused with the error of a provider's
expression. Each bound definition and package records whether no body in its reach makes a
handle, computed once from its own code and what its fillers record, so that the answer for
a description does not walk the expansion of shared fillers.

The assembly functions consume a walk. Their binding guarantees are conditional
on that walk coming from the store at the requested root.
-/

namespace Quod.Datum

public section

/-- What a reference must designate at this use. -/
inductive ExpectedItem where
  | openCode
  | definition
  | package
  | protocol
  deriving BEq

/-- A diagnostic identifies the offending store entry by digest when there is one. -/
inductive LinkError where
  | graph (error : GraphError)
  | vocabulary (error : CheckError)
  | undeclared (item : Digest)
  | code (item : Digest) (error : CheckError)
  | cycle (item : Digest)
  | wrongKind (item : Digest) (expected : ExpectedItem)
  /-- A statement-mode walk reached a protocol instance, which requires program mode. -/
  | protocolInStatement (item : Digest)
  | protocols (item : Digest)
  | bindings (item : Digest)
  deriving BEq

end

namespace Store

/-- Checked code with whether no body in its reach makes a handle. -/
private structure Certified (α : Type) (checked : α → Prop) (makesNoHandle : α → Bool) where
  val : α
  property : checked val
  plain : Bool
  plain_eq : makesNoHandle val = plain

/-- Two certified entries of the same code are the same: the record is fixed by the code. -/
private theorem Certified.ext {α : Type} {checked : α → Prop} {makesNoHandle : α → Bool}
    {first second : Certified α checked makesNoHandle} (same : first.val = second.val) :
    first = second := by
  obtain ⟨val, _, _, firstPlain⟩ := first
  obtain ⟨_, _, _, secondPlain⟩ := second
  cases same
  cases firstPlain
  cases secondPlain
  rfl

private abbrev Definition (v : Vocabulary) (statement : Bool) :=
  Certified Resolved (·.checked v statement = true) Resolved.makesNoHandle

private abbrev PackageInstance (v : Vocabulary) (statement : Bool) :=
  Certified ResolvedPackage (·.checked v statement = true) ResolvedPackage.makesNoHandle

private abbrev ProtocolInstance (v : Vocabulary) :=
  {code : ResolvedDescription // code.checked v = true}

private inductive Node (v : Vocabulary) (statement : Bool) where
  | definition (item : Def) (holds : v.holds item.vocabulary = true)
      (checks : passed (item.check statement) = true)
  | package (item : Package) (holds : v.holds item.vocabulary = true)
      (checks : passed (item.check statement) = true)
  | description (item : Description) (holds : v.holds item.vocabulary = true)
      (checks : passed item.check = true)
  | protocolOf (mode : statement = false) (instanceValue : ProtocolInstance v)
  | instanceOf (definition : Definition v statement)
  | packageOf (package : PackageInstance v statement)

private abbrev Table (v : Vocabulary) (statement : Bool) := Std.HashMap Digest (Node v statement)

variable {v : Vocabulary} {statement : Bool}

/-- On a successful walk every named dependency exists. A missing result here is an active
ancestor, including the current node in the case of a self reference. -/
private def dependency (table : Table v statement) (name : Digest) :
    Except LinkError (Node v statement) :=
  match table[name]? with
  | none => .error (.cycle name)
  | some value => .ok value

private def getDefinition (table : Table v statement) (name : Digest) :
    Except LinkError (Definition v statement) := do
  match ← dependency table name with
  | .instanceOf code => return code
  | _ => throw (.wrongKind name .definition)

private def getPackage (table : Table v statement) (name : Digest) :
    Except LinkError (PackageInstance v statement) := do
  match ← dependency table name with
  | .packageOf code => return code
  | _ => throw (.wrongKind name .package)

private def getProtocol (table : Table v statement) (name : Digest) :
    Except LinkError (ProtocolInstance v) := do
  match ← dependency table name with
  | .protocolOf _ code => return code
  | _ => throw (.wrongKind name .protocol)

private def filled {α : Type} {p : α → Prop} (entry : Subtype p × List Size) : α × List Size :=
  (entry.1.val, entry.2)

private def Certified.filled {α : Type} {checked : α → Prop} {makesNoHandle : α → Bool}
    (entry : Certified α checked makesNoHandle × List Size) : α × List Size :=
  (entry.1.val, entry.2)

/-- Whether every entry of a list records that no body in its reach makes a handle. -/
private def allPlain {α : Type} {checked : α → Prop} {makesNoHandle : α → Bool}
    (entries : List (Certified α checked makesNoHandle × List Size)) : Bool :=
  entries.all (·.1.plain)

private theorem slots_checked (slots : List (Definition v statement × List Size)) :
    checkedAll v statement (slots.map Certified.filled) = true := by
  induction slots with
  | nil => rfl
  | cons first _ ih => simp [Certified.filled, checkedAll, first.1.property, ih]

private theorem packages_checked (packages : List (PackageInstance v statement × List Size)) :
    checkedPackages v statement (packages.map Certified.filled) = true := by
  induction packages with
  | nil => rfl
  | cons first _ ih => simp [Certified.filled, checkedPackages, first.1.property, ih]

private theorem slots_plain (slots : List (Definition v statement × List Size)) :
    fillersMakeNoHandle (slots.map Certified.filled) = allPlain slots := by
  induction slots with
  | nil => rfl
  | cons first _ ih =>
    rw [allPlain] at ih
    simp [Certified.filled, fillersMakeNoHandle, allPlain, first.1.plain_eq, ih]

private theorem packages_plain (packages : List (PackageInstance v statement × List Size)) :
    packagesMakeNoHandle (packages.map Certified.filled) = allPlain packages := by
  induction packages with
  | nil => rfl
  | cons first _ ih =>
    rw [allPlain] at ih
    simp [Certified.filled, packagesMakeNoHandle, allPlain, first.1.plain_eq, ih]

private theorem protocols_checked (protocols : List (ProtocolInstance v × List Size)) :
    checkedProtocols v (protocols.map filled) = true := by
  induction protocols with
  | nil => rfl
  | cons first _ ih => simp [filled, checkedProtocols, first.1.property, ih]

private def useEdge {α : Type} (get : Digest → Except LinkError α) (edge : Filler) :
    Except LinkError (α × List Size) := do
  return (← get edge.item, edge.leading)

/-- Bind a single instance. The ambient vocabulary and the use in a statement or in a
program are fixed throughout a walk. -/
private def bind (table : Table v statement) (name : Digest) (item : Linked) :
    Except LinkError (Node v statement) := do
  let source ← dependency table item.item
  let slots ← item.slots.mapM (useEdge (getDefinition table))
  let packages ← item.packages.mapM (useEdge (getPackage table))
  let definitions := slots.map Certified.filled
  let providers := packages.map Certified.filled
  let fits (header : Header) :=
    header.fits v item.naturals item.families item.interfaces definitions providers
  match source with
  | .definition code holds checks =>
    unless item.protocols.isEmpty do throw (.protocols name)
    if ok : fits code.toHeader then
      return .instanceOf ⟨.mk code item.naturals item.families item.interfaces
        definitions providers, by
          simp only [Resolved.checked, Bool.and_eq_true]
          exact ⟨⟨⟨⟨holds, checks⟩, ok⟩, slots_checked slots⟩, packages_checked packages⟩,
        code.body.makesNoHandle && allPlain slots && allPlain packages, by
          rw [Resolved.makesNoHandle, slots_plain, packages_plain]⟩
    else throw (.bindings name)
  | .package code holds checks =>
    unless item.protocols.isEmpty do throw (.protocols name)
    if ok : fits code.toHeader then
      return .packageOf ⟨.mk code item.naturals item.families item.interfaces
        definitions providers, by
          simp only [ResolvedPackage.checked, Bool.and_eq_true]
          exact ⟨⟨⟨⟨holds, checks⟩, ok⟩, slots_checked slots⟩, packages_checked packages⟩,
        code.makesNoHandle && allPlain slots && allPlain packages, by
          rw [ResolvedPackage.makesNoHandle, slots_plain, packages_plain]⟩
    else throw (.bindings name)
  | .description d holds checks =>
    if mode : statement = false then
      let protocols ← item.protocols.mapM (useEdge (getProtocol table))
      let children := protocols.map filled
      if ok : d.fits v item.naturals item.families item.interfaces definitions providers children then
        if plain : allPlain slots && allPlain packages then
          return .protocolOf mode ⟨.mk d item.naturals item.families item.interfaces
            definitions providers children, by
              simp only [Bool.and_eq_true] at plain
              simp only [ResolvedDescription.checked, Bool.and_eq_true]
              exact ⟨⟨⟨⟨⟨⟨⟨holds, checks⟩, ok⟩, by rw [← mode]; exact slots_checked slots⟩,
                by rw [← mode]; exact packages_checked packages⟩,
                (slots_plain slots).trans plain.1⟩, (packages_plain packages).trans plain.2⟩,
                protocols_checked protocols⟩⟩
        else throw (.code name (.provider "handle"))
      else throw (.bindings name)
    else throw (.protocolInStatement name)
  | _ => throw (.wrongKind item.item .openCode)

/-- Check each open item once, even if there are many instances of it. -/
private def finish (table : Table v statement) (name : Digest) (item : Item) :
    Except LinkError (Node v statement) :=
  match item with
  | .definition code =>
    if holds : v.holds code.vocabulary then
      match checks : code.check statement with
      | .error error => .error (.code name error)
      | .ok () => .ok (.definition code holds (by rw [checks]; rfl))
    else .error (.undeclared name)
  | .package code =>
    if holds : v.holds code.vocabulary then
      match checks : code.check statement with
      | .error error => .error (.code name error)
      | .ok () => .ok (.package code holds (by rw [checks]; rfl))
    else .error (.undeclared name)
  | .linked linked => bind table name linked
  | .description d =>
    if holds : v.holds d.vocabulary then
      match checks : d.check with
      | .error error => .error (.code name error)
      | .ok () => .ok (.description d holds (by rw [checks]; rfl))
    else .error (.undeclared name)

private def remember (table : Table v statement) (pair : Digest × Item) :
    Except LinkError (Table v statement) := do
  let node ← finish table pair.1 pair.2
  return table.insert pair.1 node

/-- Build ordinary code from a completed walk in the given mode. -/
public def assembleDefinition (v : Vocabulary) (statement : Bool) (entry : Digest) (walk : Walk) :
    Except LinkError {d : Resolved // d.checked v statement = true} := do
  let table ← walk.finished.foldlM remember (∅ : Table v statement)
  let found ← getDefinition table entry
  return ⟨found.val, found.property⟩

/-- Build a protocol environment from a completed walk, always in program mode. -/
public def assembleDescription (v : Vocabulary) (entry : Digest) (walk : Walk) :
    Except LinkError {d : ResolvedDescription // d.checked v = true} := do
  let table ← walk.finished.foldlM remember (∅ : Table v false)
  getProtocol table entry

/-! ## Agreement with the store -/

private def Corresponds (store : Store) (name : Digest) : Node v statement → Prop
  | .definition code .. => store.find name = some (.definition code)
  | .package code .. => store.find name = some (.package code)
  | .description d .. => store.find name = some (.description d)
  | .protocolOf _ d => store.Describes name d.val
  | .instanceOf code => store.Defines name code.val
  | .packageOf code => store.Provides name code.val

/-- Every cached result reads the exact open item or the exact binding under its name. -/
private def Valid (store : Store) (table : Table v statement) : Prop :=
  ∀ name node, table[name]? = some node → Corresponds store name node

variable {store : Store} {table : Table v statement} {name : Digest}

private theorem ok_bind {α β : Type} {first : Except LinkError α}
    {rest : α → Except LinkError β} {value : β} (ok : first >>= rest = .ok value) :
    ∃ middle, first = .ok middle ∧ rest middle = .ok value := by
  cases first with
  | error => cases ok
  | ok middle => exact ⟨middle, rfl, ok⟩

private theorem Valid.dependency (valid : Valid store table) {node : Node v statement}
    (present : dependency table name = .ok node) : Corresponds store name node := by
  unfold Store.dependency at present
  split at present
  · contradiction
  · cases present
    exact valid _ _ (by assumption)

private theorem Valid.definition (valid : Valid store table) {code : Definition v statement}
    (present : getDefinition table name = .ok code) : store.Defines name code.val := by
  obtain ⟨node, found, read⟩ := ok_bind present
  have correct := valid.dependency found
  cases node <;> cases read
  exact correct

private theorem Valid.package (valid : Valid store table) {code : PackageInstance v statement}
    (present : getPackage table name = .ok code) : store.Provides name code.val := by
  obtain ⟨node, found, read⟩ := ok_bind present
  have correct := valid.dependency found
  cases node <;> cases read
  exact correct

private theorem Valid.protocol (valid : Valid store table) {code : ProtocolInstance v}
    (present : getProtocol table name = .ok code) : store.Describes name code.val := by
  obtain ⟨node, found, read⟩ := ok_bind present
  have correct := valid.dependency found
  cases node <;> cases read
  exact correct

private theorem read_cons {α : Type} {get : Digest → Except LinkError α}
    {edge : Filler} {edges : List Filler} {values : List (α × List Size)}
    (read : (edge :: edges).mapM (useEdge get) = .ok values) :
    ∃ first rest, get edge.item = .ok first ∧ edges.mapM (useEdge get) = .ok rest ∧
      values = (first, edge.leading) :: rest := by
  rw [List.mapM_cons] at read
  obtain ⟨pair, head, tail⟩ := ok_bind read
  obtain ⟨first, found, eq⟩ := ok_bind head
  cases eq
  obtain ⟨rest, later, eq⟩ := ok_bind tail
  cases eq
  exact ⟨first, rest, found, later, rfl⟩

private theorem Valid.slots (valid : Valid store table) {edges : List Filler}
    {slots : List (Definition v statement × List Size)}
    (read : edges.mapM (useEdge (getDefinition table)) = .ok slots) :
    store.BindsSlots edges (slots.map Certified.filled) := by
  induction edges generalizing slots with
  | nil => cases read; exact .nil
  | cons _ _ ih =>
    obtain ⟨_, _, found, later, rfl⟩ := read_cons read
    exact .cons (valid.definition found) (ih later)

private theorem Valid.packages (valid : Valid store table) {edges : List Filler}
    {packages : List (PackageInstance v statement × List Size)}
    (read : edges.mapM (useEdge (getPackage table)) = .ok packages) :
    store.BindsPackages edges (packages.map Certified.filled) := by
  induction edges generalizing packages with
  | nil => cases read; exact .nil
  | cons _ _ ih =>
    obtain ⟨_, _, found, later, rfl⟩ := read_cons read
    exact .cons (valid.package found) (ih later)

private theorem Valid.protocols (valid : Valid store table) {edges : List Filler}
    {protocols : List (ProtocolInstance v × List Size)}
    (read : edges.mapM (useEdge (getProtocol table)) = .ok protocols) :
    store.BindsProtocols edges (protocols.map filled) := by
  induction edges generalizing protocols with
  | nil => cases read; exact .nil
  | cons _ _ ih =>
    obtain ⟨_, _, found, later, rfl⟩ := read_cons read
    exact .cons (valid.protocol found) (ih later)

private theorem Valid.binding (valid : Valid store table) {item : Linked} {node : Node v statement}
    (raw : store.find name = some (.linked item))
    (success : bind table name item = .ok node) : Corresponds store name node := by
  unfold bind at success
  obtain ⟨source, found, rest⟩ := ok_bind success
  obtain ⟨_, slots, rest⟩ := ok_bind rest
  obtain ⟨_, packages, done⟩ := ok_bind rest
  have openItem := valid.dependency found
  have calls := valid.slots slots
  have uses := valid.packages packages
  dsimp only at done
  cases source with
  | instanceOf | packageOf | protocolOf => cases done
  | definition =>
    dsimp only at done
    split at done
    · rename_i allowed
      have closed : item.protocols = [] := by simpa using allowed
      split at done <;> cases done
      exact Defines.bind raw openItem closed calls uses
    · contradiction
  | package =>
    dsimp only at done
    split at done
    · rename_i allowed
      have closed : item.protocols = [] := by simpa using allowed
      split at done <;> cases done
      exact Provides.bind raw openItem closed calls uses
    · contradiction
  | description =>
    dsimp only at done
    split at done
    · obtain ⟨_, protocols, final⟩ := ok_bind done
      have children := valid.protocols protocols
      split at final
      · split at final <;> cases final
        exact Describes.bind raw openItem calls uses children
      · cases final
    · contradiction

private theorem Valid.finish (valid : Valid store table) {item : Item} {node : Node v statement}
    (raw : store.find name = some item)
    (success : finish table name item = .ok node) : Corresponds store name node := by
  cases item with
  | linked => exact valid.binding raw success
  | description | definition | package =>
    dsimp only [Store.finish] at success
    split at success
    · split at success <;> cases success
      exact raw
    · contradiction

private theorem Valid.remember (valid : Valid store table) {pair : Digest × Item}
    {next : Table v statement} (raw : store.find pair.1 = some pair.2)
    (added : remember table pair = .ok next) : Valid store next := by
  obtain ⟨new, built, eq⟩ := ok_bind added
  cases eq
  intro key node lookup
  rw [Std.HashMap.getElem?_insert] at lookup
  split at lookup
  · rename_i same
    cases lookup
    exact (beq_iff_eq.mp same) ▸ valid.finish raw built
  · exact valid _ _ lookup

private theorem Valid.fold (valid : Valid store table) {items : List (Digest × Item)}
    {result : Table v statement} (known : ∀ pair ∈ items, store.find pair.1 = some pair.2)
    (success : items.foldlM Store.remember table = .ok result) : Valid store result := by
  induction items generalizing table with
  | nil => cases success; exact valid
  | cons _ _ ih =>
    rw [List.foldlM_cons] at success
    obtain ⟨_, added, later⟩ := ok_bind success
    obtain ⟨here, rest⟩ := List.forall_mem_cons.mp known
    exact ih (valid.remember here added) rest later

public theorem defines_of_assembly {entry : Digest} {walk : Walk}
    {code : {d : Resolved // d.checked v statement = true}}
    (found : store.walk entry = .ok walk) (built : assembleDefinition v statement entry walk = .ok code) :
    store.Defines entry code.val := by
  obtain ⟨_, populated, rest⟩ := ok_bind built
  obtain ⟨_, chosen, returned⟩ := ok_bind rest
  cases returned
  have empty : Valid store (∅ : Table v statement) := by simp [Valid]
  have known := (coverage found).unique
  exact (empty.fold (fun pair member =>
    (store.find_eq_iff _ _).mpr (known pair member)) populated).definition chosen

public theorem describes_of_assembly {entry : Digest} {walk : Walk}
    {code : {d : ResolvedDescription // d.checked v = true}}
    (found : store.walk entry = .ok walk) (built : assembleDescription v entry walk = .ok code) :
    store.Describes entry code.val := by
  obtain ⟨_, populated, chosen⟩ := ok_bind built
  have empty : Valid store (∅ : Table v false) := by simp [Valid]
  have known := (coverage found).unique
  exact (empty.fold (fun pair member =>
    (store.find_eq_iff _ _).mpr (known pair member)) populated).protocol chosen

/-! ## Completeness of checking in dependency order -/

/-- A known node has a certificate for the expected result. A cached node
delivers every certified result for that name. -/
private def Known (store : Store) (v : Vocabulary) (statement : Bool) (name : Digest) : Prop :=
  ∃ node : Node v statement, Corresponds store name node

private def Cached (store : Store) (table : Table v statement) (name : Digest) : Prop :=
  ∀ node, Corresponds store name node → dependency table name = .ok node

private theorem passed_iff {result : Except CheckError Unit} :
    passed result = true ↔ result = .ok () := by cases result <;> simp [passed]

private theorem slots_of_bindings {edges : List Filler} {slots : List (Resolved × List Size)}
    (calls : store.BindsSlots edges slots)
    (checks : checkedAll v statement slots = true) :
    (∀ edge ∈ edges, Known store v statement edge.item) ∧
    ∀ table : Table v statement, (∀ edge ∈ edges, Cached store table edge.item) →
      ∃ actual, edges.mapM (useEdge (getDefinition table)) = .ok actual ∧
        actual.map Certified.filled = slots := by
  induction edges generalizing slots with
  | nil =>
    cases calls
    exact ⟨by simp, fun _ _ => ⟨[], rfl, rfl⟩⟩
  | cons edge rest ih =>
    cases calls with
    | @cons _ code _ _ here tail =>
      rw [checkedAll, Bool.and_eq_true] at checks
      obtain ⟨known, later⟩ := ih tail checks.2
      let entry : Definition v statement := ⟨code, checks.1, code.makesNoHandle, rfl⟩
      let node : Node v statement := .instanceOf entry
      refine ⟨List.forall_mem_cons.mpr ⟨⟨node, here⟩, known⟩, ?_⟩
      intro table cached
      rw [List.forall_mem_cons] at cached
      obtain ⟨actual, read, result⟩ := later table cached.2
      have head : getDefinition table edge.item = .ok entry := by
        rw [getDefinition, cached.1 node here]
        rfl
      refine ⟨(entry, edge.leading) :: actual, ?_, ?_⟩
      · rw [List.mapM_cons, read, useEdge, head]
        rfl
      · rw [List.map_cons, result]
        rfl

private theorem packages_of_bindings {edges : List Filler} {packages : List (ResolvedPackage × List Size)}
    (uses : store.BindsPackages edges packages)
    (checks : checkedPackages v statement packages = true) :
    (∀ edge ∈ edges, Known store v statement edge.item) ∧
    ∀ table : Table v statement, (∀ edge ∈ edges, Cached store table edge.item) →
      ∃ actual, edges.mapM (useEdge (getPackage table)) = .ok actual ∧
        actual.map Certified.filled = packages := by
  induction edges generalizing packages with
  | nil =>
    cases uses
    exact ⟨by simp, fun _ _ => ⟨[], rfl, rfl⟩⟩
  | cons edge rest ih =>
    cases uses with
    | @cons _ code _ _ here tail =>
      rw [checkedPackages, Bool.and_eq_true] at checks
      obtain ⟨known, later⟩ := ih tail checks.2
      let entry : PackageInstance v statement := ⟨code, checks.1, code.makesNoHandle, rfl⟩
      let node : Node v statement := .packageOf entry
      refine ⟨List.forall_mem_cons.mpr ⟨⟨node, here⟩, known⟩, ?_⟩
      intro table cached
      rw [List.forall_mem_cons] at cached
      obtain ⟨actual, read, result⟩ := later table cached.2
      have head : getPackage table edge.item = .ok entry := by
        rw [getPackage, cached.1 node here]
        rfl
      refine ⟨(entry, edge.leading) :: actual, ?_, ?_⟩
      · rw [List.mapM_cons, read, useEdge, head]
        rfl
      · rw [List.map_cons, result]
        rfl

private theorem protocols_of_bindings (mode : statement = false) {edges : List Filler} {protocols : List (ResolvedDescription × List Size)}
    (uses : store.BindsProtocols edges protocols)
    (checks : checkedProtocols v protocols = true) :
    (∀ edge ∈ edges, Known store v statement edge.item) ∧
    ∀ table : Table v statement, (∀ edge ∈ edges, Cached store table edge.item) →
      ∃ actual, edges.mapM (useEdge (getProtocol table)) = .ok actual ∧
        actual.map filled = protocols := by
  induction edges generalizing protocols with
  | nil =>
    cases uses
    exact ⟨by simp, fun _ _ => ⟨[], rfl, rfl⟩⟩
  | cons edge rest ih =>
    cases uses with
    | @cons _ code _ _ here tail =>
      rw [checkedProtocols, Bool.and_eq_true] at checks
      obtain ⟨known, later⟩ := ih tail checks.2
      let node : Node v statement := .protocolOf mode ⟨code, checks.1⟩
      refine ⟨List.forall_mem_cons.mpr ⟨⟨node, here⟩, known⟩, ?_⟩
      intro table cached
      rw [List.forall_mem_cons] at cached
      obtain ⟨actual, read, result⟩ := later table cached.2
      have head : getProtocol table edge.item = .ok ⟨code, checks.1⟩ := by
        rw [getProtocol, cached.1 node here]
        rfl
      refine ⟨(⟨code, checks.1⟩, edge.leading) :: actual, ?_, ?_⟩
      · rw [List.mapM_cons, read, useEdge, head]
        rfl
      · rw [List.map_cons, result]
        rfl

private theorem allChildren {item : Linked} (p : Digest → Prop) :
    (∀ child ∈ (Item.linked item).names, p child) ↔
    p item.item ∧ (∀ edge ∈ item.slots, p edge.item) ∧
      (∀ edge ∈ item.packages, p edge.item) ∧ (∀ edge ∈ item.protocols, p edge.item) := by
  simp only [Item.names, List.map_append, List.forall_mem_cons, List.forall_mem_append,
    List.forall_mem_map, and_assoc]

private theorem children {item : Linked} (closed : item.protocols = [])
    (p : Digest → Prop) :
    (∀ child ∈ (Item.linked item).names, p child) ↔
    p item.item ∧ (∀ edge ∈ item.slots, p edge.item) ∧
      (∀ edge ∈ item.packages, p edge.item) := by
  simp only [Item.names, closed, List.append_nil, List.map_append, List.forall_mem_cons,
    List.forall_mem_append, List.forall_mem_map]

/-- One local certificate gives certificates for all immediate children and fixes the
answer of the linker when all those children have been cached. -/
private theorem Corresponds.step {node : Node v statement} (expected : Corresponds store name node) :
    ∃ item, store.find name = some item ∧
      (∀ child ∈ item.names, Known store v statement child) ∧
      ∀ table : Table v statement, (∀ child ∈ item.names, Cached store table child) →
        finish table name item = .ok node := by
  cases node with
  | definition code holds checks =>
    refine ⟨.definition code, expected, by simp [Item.names], fun _ _ => ?_⟩
    simp only [finish, holds, ↓reduceDIte]
    split
    · rename_i refused
      rw [passed_iff.mp checks] at refused
      contradiction
    · rfl
  | package code holds checks =>
    refine ⟨.package code, expected, by simp [Item.names], fun _ _ => ?_⟩
    simp only [finish, holds, ↓reduceDIte]
    split
    · rename_i refused
      rw [passed_iff.mp checks] at refused
      contradiction
    · rfl
  | description code holds checks =>
    refine ⟨.description code, expected, by simp [Item.names], fun _ _ => ?_⟩
    simp only [finish, holds, ↓reduceDIte]
    split
    · rename_i refused
      rw [passed_iff.mp checks] at refused
      contradiction
    · rfl
  | protocolOf mode code =>
    subst statement
    obtain ⟨_, checks⟩ := code
    cases expected with
    | @bind _ item body slots packages protocols found source calls uses children =>
      simp only [ResolvedDescription.checked, Bool.and_eq_true] at checks
      obtain ⟨⟨⟨⟨⟨⟨⟨holds, checked⟩, fits⟩, slotChecks⟩, packageChecks⟩, slotsPlain⟩,
        packagesPlain⟩, childChecks⟩ := checks
      obtain ⟨slotNodes, loadSlots⟩ := slots_of_bindings calls slotChecks
      obtain ⟨packageNodes, loadPackages⟩ := packages_of_bindings uses packageChecks
      obtain ⟨childNodes, loadProtocols⟩ := protocols_of_bindings (statement := false) rfl children childChecks
      let openItem : Node v false := .description body holds checked
      refine ⟨_, found, (allChildren _).mpr
        ⟨⟨openItem, source⟩, slotNodes, packageNodes, childNodes⟩, ?_⟩
      intro table cached
      obtain ⟨openHere, slotsHere, packagesHere, protocolsHere⟩ := (allChildren _).mp cached
      obtain ⟨actualSlots, readSlots, slotsEq⟩ := loadSlots table slotsHere
      obtain ⟨actualPackages, readPackages, packagesEq⟩ := loadPackages table packagesHere
      obtain ⟨_, readProtocols, protocolsEq⟩ := loadProtocols table protocolsHere
      have slotsFlag : allPlain actualSlots = true := by
        rw [← slots_plain, slotsEq]
        exact slotsPlain
      have packagesFlag : allPlain actualPackages = true := by
        rw [← packages_plain, packagesEq]
        exact packagesPlain
      simp only [finish, bind, openHere openItem source, readSlots, readPackages,
        readProtocols, Bind.bind, Except.bind, openItem, slotsEq, packagesEq, protocolsEq, fits,
        slotsFlag, packagesFlag, Bool.and_self, ↓reduceDIte]
      rfl
  | instanceOf code =>
    obtain ⟨_, checks, _, plainEq⟩ := code
    cases expected with
    | @bind _ item body slots packages found source closed calls uses =>
      simp only [Resolved.checked, Bool.and_eq_true] at checks
      obtain ⟨⟨⟨⟨holds, checked⟩, fits⟩, slotChecks⟩, packageChecks⟩ := checks
      obtain ⟨slotNodes, loadSlots⟩ := slots_of_bindings calls slotChecks
      obtain ⟨packageNodes, loadPackages⟩ := packages_of_bindings uses packageChecks
      let openItem : Node v statement := .definition body holds checked
      refine ⟨_, found, (children closed _).mpr
        ⟨⟨openItem, source⟩, slotNodes, packageNodes⟩, ?_⟩
      intro table cached
      obtain ⟨openHere, slotsHere, packagesHere⟩ := (children closed _).mp cached
      obtain ⟨_, readSlots, slotsEq⟩ := loadSlots table slotsHere
      obtain ⟨_, readPackages, packagesEq⟩ := loadPackages table packagesHere
      simp only [finish, bind, closed, List.isEmpty_nil, ↓reduceIte, openHere openItem source,
        readSlots, readPackages, Bind.bind, Except.bind, openItem, slotsEq, packagesEq, fits,
        ↓reduceDIte]
      exact congrArg _ (congrArg _ (Certified.ext rfl))
  | packageOf code =>
    obtain ⟨_, checks, _, plainEq⟩ := code
    cases expected with
    | @bind _ item body slots packages found source closed calls uses =>
      simp only [ResolvedPackage.checked, Bool.and_eq_true] at checks
      obtain ⟨⟨⟨⟨holds, checked⟩, fits⟩, slotChecks⟩, packageChecks⟩ := checks
      obtain ⟨slotNodes, loadSlots⟩ := slots_of_bindings calls slotChecks
      obtain ⟨packageNodes, loadPackages⟩ := packages_of_bindings uses packageChecks
      let openItem : Node v statement := .package body holds checked
      refine ⟨_, found, (children closed _).mpr
        ⟨⟨openItem, source⟩, slotNodes, packageNodes⟩, ?_⟩
      intro table cached
      obtain ⟨openHere, slotsHere, packagesHere⟩ := (children closed _).mp cached
      obtain ⟨_, readSlots, slotsEq⟩ := loadSlots table slotsHere
      obtain ⟨_, readPackages, packagesEq⟩ := loadPackages table packagesHere
      simp only [finish, bind, closed, List.isEmpty_nil, ↓reduceIte, openHere openItem source,
        readSlots, readPackages, Bind.bind, Except.bind, openItem, slotsEq, packagesEq, fits,
        ↓reduceDIte]
      exact congrArg _ (congrArg _ (Certified.ext rfl))

private theorem Known.below {entry : Digest} (root : Known store v statement entry)
    (path : store.Reachable entry name) : Known store v statement name := by
  induction path with
  | root => exact root
  | edge _ found child earlier =>
    obtain ⟨_, expected⟩ := earlier
    obtain ⟨_, raw, next, _⟩ := expected.step
    rw [raw] at found
    cases found
    exact next _ child

private theorem Cached.add {item : Item} (raw : store.find name = some item)
    (known : Known store v statement name) (ready : ∀ child ∈ item.names, Cached store table child) :
    ∃ next, remember table (name, item) = .ok next ∧ Cached store next name ∧
      ∀ other, Cached store table other → Cached store next other := by
  have answers : ∀ node : Node v statement, Corresponds store name node →
      finish table name item = .ok node := by
    intro node expected
    obtain ⟨_, here, _, run⟩ := expected.step
    rw [raw] at here
    cases here
    exact run table ready
  obtain ⟨node, expected⟩ := known
  have done := answers node expected
  have here : Cached store (table.insert name node) name := by
    intro other correct
    have same := answers other correct
    rw [done] at same
    cases same
    simp [dependency]
  refine ⟨table.insert name node, ?_, here, ?_⟩
  · simp only [remember, done]
    rfl
  intro other cached
  by_cases same : name = other
  · exact same ▸ here
  intro old correct
  simpa [dependency, Std.HashMap.getElem?_insert, same] using cached old correct

/-- Each prefix of the completion order admits the certified results under its keys. -/
private theorem cache_of_order {items : List (Digest × Item)} (order : InOrder items)
    (known : ∀ pair ∈ items, store.find pair.1 = some pair.2 ∧
      Known store v statement pair.1) :
    ∃ table : Table v statement, items.foldlM remember ∅ = .ok table ∧
      ∀ key ∈ items.map Prod.fst, Cached store table key := by
  induction order with
  | nil => exact ⟨∅, rfl, by simp⟩
  | @snoc earlier name item _ ready ih =>
    rw [List.forall_mem_append] at known
    obtain ⟨table, built, cached⟩ := ih known.1
    obtain ⟨raw, current⟩ := known.2 (name, item) List.mem_cons_self
    obtain ⟨next, add, here, preserve⟩ :=
      Cached.add raw current (fun key member => cached key (ready key member))
    refine ⟨next, ?_, ?_⟩
    · rw [List.foldlM_append, built]
      dsimp only at add
      simp only [List.foldlM_cons, List.foldlM_nil, Bind.bind, Except.bind, add]
      rfl
    · intro key member
      simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_singleton] at member
      exact member.elim (fun earlier => preserve key (cached key earlier)) (fun h => h.symm ▸ here)

private theorem ready_cache {entry : Digest} (good : Known store v statement entry)
    (finite : Acc store.Dependency entry) :
    ∃ walk table, store.walk entry = .ok walk ∧
      walk.finished.foldlM remember (∅ : Table v statement) = .ok table ∧
      Cached store table entry := by
  have closed : ∀ key, store.Reachable entry key → ∃ item, store.find key = some item := by
    intro key path
    obtain ⟨_, expected⟩ := good.below path
    obtain ⟨_, raw, _⟩ := expected.step
    exact ⟨_, raw⟩
  obtain ⟨result, walked, order⟩ := walk_complete closed finite
  have visited := coverage walked
  have names : ∀ key, key ∈ result.finished.map Prod.fst ↔ store.Reachable entry key :=
    fun key => visited.same.mem_iff.trans (visited.exactNames key)
  obtain ⟨table, built, cached⟩ := cache_of_order (v := v) (statement := statement)
    (store := store) order (fun pair member =>
      ⟨(store.find_eq_iff _ _).mpr (visited.unique pair member),
        good.below ((names _).mp (List.mem_map_of_mem member))⟩)
  exact ⟨result, table, walked, built, cached entry ((names _).mpr .root)⟩

public theorem assemble_definition_complete {entry : Digest} {code : Resolved}
    (bound : store.Defines entry code) (checks : code.checked v statement = true) :
    ∃ result, store.walk entry = .ok result ∧
      assembleDefinition v statement entry result = .ok ⟨code, checks⟩ := by
  let root : Node v statement := .instanceOf ⟨code, checks, code.makesNoHandle, rfl⟩
  have good : Known store v statement entry := ⟨root, bound⟩
  obtain ⟨result, table, walked, built, cached⟩ := ready_cache good bound.accessible
  have chosen : assembleDefinition v statement entry result = .ok ⟨code, checks⟩ := by
    have here := cached root bound
    simp only [assembleDefinition, built, Bind.bind, Except.bind, getDefinition, here]
    rfl
  exact ⟨result, walked, chosen⟩

public theorem assemble_description_complete {entry : Digest} {d : ResolvedDescription}
    (bound : store.Describes entry d) (checks : d.checked v = true) :
    ∃ result, store.walk entry = .ok result ∧
      assembleDescription v entry result = .ok ⟨d, checks⟩ := by
  let root : Node v false := .protocolOf rfl ⟨d, checks⟩
  have good : Known store v false entry := ⟨root, bound⟩
  obtain ⟨result, _, walked, built, cached⟩ := ready_cache good bound.accessible
  have chosen : assembleDescription v entry result = .ok ⟨d, checks⟩ := by
    have here := cached root bound
    simp only [assembleDescription, built, Bind.bind, Except.bind, getProtocol, here]
    rfl
  exact ⟨result, walked, chosen⟩

end Store

end Quod.Datum
