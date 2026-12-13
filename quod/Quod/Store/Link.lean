module

public import Quod.Store.Table

/-!
# Linking one checked root

Start at one linked definition or description. The walk and the table construction
are common to both. Resolution agrees exactly with the finite binding relation,
assuming only the checks on the right sides of the two characterization theorems.
The store supplies the association between names and items. A reader of untrusted
bytes will also have to verify canonical encodings and recompute each digest.
-/

namespace Quod.Datum

public section

/-- One checked entry and the order in which its dependencies were first visited. -/
structure Resolution (vocabulary : Vocabulary) (statement : Bool) where private mk ::
  code : Resolved
  reached : List Digest
  valid : vocabulary.check = .ok ()
  checked : code.checked vocabulary statement = true

/-- All views of one checked instance can be requested from this value. -/
structure DescriptionResolution (v : Vocabulary) where private mk ::
  instanceValue : ResolvedDescription
  reached : List Digest
  valid : v.check = .ok ()
  checked : instanceValue.checked v = true

end

namespace Store

variable {store : Store} {v : Vocabulary} {statement : Bool}

/-- Resolve and check the definition at one root. In statement mode every filler may use
functions reserved for statements. An executable entry is linked in program mode. -/
public def link (store : Store) (vocabulary : Vocabulary) (entry : Digest)
    (statement : Bool := false) : Except LinkError (Resolution vocabulary statement) :=
  match store.walk entry with
  | .error error => .error (.graph error)
  | .ok walk =>
    match valid : vocabulary.check with
    | .error error => .error (.vocabulary error)
    | .ok () =>
      (assembleDefinition vocabulary statement entry walk).map fun checked =>
        ⟨checked.val, walk.reached, valid, checked.property⟩

/-- The code alone, if the entry links. Use `link` for the check, dependencies or error. -/
@[expose] public def resolve (store : Store) (vocabulary : Vocabulary) (entry : Digest)
    (statement : Bool := false) : Option Resolved :=
  (store.link vocabulary entry statement).toOption.map (·.code)

/-- A change outside the rooted component cannot change either the code or the error. -/
public theorem link_eq {left right : Store} {entry : Digest} (same : left.Agrees right entry) :
    left.link v entry statement = right.link v entry statement := by
  rw [link, link, walk_eq same]

public theorem link_perm {left right : Store} (order : left.items.Perm right.items)
    (entry : Digest) : left.link v entry statement = right.link v entry statement :=
  link_eq (agrees_of_perm order entry)

public theorem resolve_perm {left right : Store} (order : left.items.Perm right.items)
    (entry : Digest) : left.resolve v entry statement = right.resolve v entry statement := by
  rw [resolve, resolve, link_perm order]

private theorem built_of_link {store : Store} {entry : Digest} {result : Resolution v statement}
    (linked : store.link v entry statement = .ok result) :
    ∃ walk code, store.walk entry = .ok walk ∧ assembleDefinition v statement entry walk = .ok code ∧
      result.code = code.val ∧ result.reached = walk.reached := by
  unfold link at linked
  split at linked
  · contradiction
  · rename_i walk found
    split at linked
    · contradiction
    · cases built : assembleDefinition v statement entry walk with
      | error => simp [built, Except.map] at linked
      | ok code =>
        simp [built, Except.map] at linked
        subst result
        exact ⟨walk, code, found, built, rfl, rfl⟩

/-- The dependencies of checked code are precisely the first visits in the raw walk. -/
public theorem reach_of_link {store : Store} {entry : Digest} {result : Resolution v statement}
    (linked : store.link v entry statement = .ok result) :
    store.reach entry = some result.reached := by
  obtain ⟨_, _, found, _, _, names⟩ := built_of_link linked
  rw [reach, found, names]
  rfl

/-- A caller taking just the code still obtains the premise of the law of checked code. -/
public theorem checked_of_resolve {store : Store} {entry : Digest} {code : Resolved}
    (found : store.resolve v entry statement = some code) :
    code.checked v statement = true := by
  unfold resolve at found
  cases linked : store.link v entry statement with
  | error => simp [linked, Except.toOption] at found
  | ok result =>
    simp [linked, Except.toOption] at found
    exact found ▸ result.checked

/-- Each edge of the returned code agrees with the store, down to the slot order and the
leading arguments at every occurrence. -/
public theorem defines_of_link {entry : Digest} {result : Resolution v statement}
    (linked : store.link v entry statement = .ok result) : store.Defines entry result.code := by
  obtain ⟨_, _, found, built, code, _⟩ := built_of_link linked
  rw [code]
  exact defines_of_assembly found built

/-- Successful linking excludes every cycle reachable from this root. -/
public theorem accessible_of_link {entry : Digest} {result : Resolution v statement}
    (linked : store.link v entry statement = .ok result) : Acc store.Dependency entry :=
  (defines_of_link linked).accessible

/-- Every finite binding that passes the recursive check is linked in this vocabulary.
Sharing a filler cannot cause a refusal or change its expansion. -/
public theorem link_complete {entry : Digest} {code : Resolved}
    (valid : v.check = .ok ()) (bound : store.Defines entry code)
    (checks : code.checked v statement = true) :
    ∃ result, store.link v entry statement = .ok result ∧ result.code = code := by
  obtain ⟨result, walked, chosen⟩ := assemble_definition_complete bound checks
  simp only [link, walked]
  split
  · rename_i failed
    rw [valid] at failed
    contradiction
  · rw [chosen]
    exact ⟨_, rfl, rfl⟩

/-- Resolution is exactly the independent binding relation with the vocabulary and code
checks. No assumption about unrelated items, storage order, a traversal or a cache occurs
on the right. -/
public theorem resolve_eq_some_iff {entry : Digest} {code : Resolved} :
    store.resolve v entry statement = some code ↔
      v.check = .ok () ∧ store.Defines entry code ∧ code.checked v statement = true := by
  constructor
  · unfold resolve
    cases linked : store.link v entry statement with
    | error => simp [Except.toOption]
    | ok result =>
      intro found
      simp only [Except.toOption, Option.map_some, Option.some.injEq] at found
      subst code
      exact ⟨result.valid, defines_of_link linked, result.checked⟩
  · rintro ⟨valid, bound, checked⟩
    obtain ⟨result, linked, rfl⟩ := link_complete valid bound checked
    rw [resolve, linked]
    rfl

/-! ## Protocol roots -/

private def fromWalk (vocabulary : Vocabulary) (entry : Digest)
    (walked : Except GraphError Walk) : Except LinkError (DescriptionResolution vocabulary) :=
  match walked with
  | .error error => .error (.graph error)
  | .ok walk =>
    match valid : vocabulary.check with
    | .error error => .error (.vocabulary error)
    | .ok () =>
      (assembleDescription vocabulary entry walk).map fun checked =>
        ⟨checked.val, walk.reached, valid, checked.property⟩

/-- Link once before making any decisions about role groups. -/
public def linkDescription (store : Store) (vocabulary : Vocabulary) (entry : Digest) :
    Except LinkError (DescriptionResolution vocabulary) :=
  fromWalk vocabulary entry (store.walk entry)

/-- Use the same index for the walk and for the later lookups of protocol edges. -/
public def Indexed.linkDescription (index : Indexed store) (v : Vocabulary) (entry : Digest) :
    Except LinkError (DescriptionResolution v) :=
  fromWalk v entry (index.walk entry)

public theorem Indexed.linkDescription_eq (index : Indexed store) (v : Vocabulary) (entry : Digest) :
    index.linkDescription v entry = store.linkDescription v entry := by
  rw [Indexed.linkDescription, index.walk_eq, Store.linkDescription]

@[expose] public def resolveDescription (store : Store) (v : Vocabulary) (entry : Digest) :
    Option ResolvedDescription :=
  (store.linkDescription v entry).toOption.map (·.instanceValue)

public theorem linkDescription_eq {left right : Store} {entry : Digest}
    (same : left.Agrees right entry) :
    left.linkDescription v entry = right.linkDescription v entry := by
  rw [linkDescription, linkDescription, walk_eq same]

public theorem linkDescription_perm {left right : Store} (order : left.items.Perm right.items)
    (entry : Digest) : left.linkDescription v entry = right.linkDescription v entry :=
  linkDescription_eq (agrees_of_perm order entry)

private theorem built_of_description {store : Store} {entry : Digest} {result : DescriptionResolution v}
    (linked : store.linkDescription v entry = .ok result) :
    ∃ walk code, store.walk entry = .ok walk ∧ assembleDescription v entry walk = .ok code ∧
      result.instanceValue = code.val ∧ result.reached = walk.reached := by
  unfold linkDescription fromWalk at linked
  split at linked
  · contradiction
  · rename_i walk found
    split at linked
    · contradiction
    · cases built : assembleDescription v entry walk with
      | error => simp [built, Except.map] at linked
      | ok code =>
        simp [built, Except.map] at linked
        subst result
        exact ⟨walk, code, found, built, rfl, rfl⟩

public theorem describes_of_link {entry : Digest} {result : DescriptionResolution v}
    (linked : store.linkDescription v entry = .ok result) :
    store.Describes entry result.instanceValue := by
  obtain ⟨_, _, found, built, code, _⟩ := built_of_description linked
  rw [code]
  exact describes_of_assembly found built

public theorem reach_of_description {entry : Digest} {result : DescriptionResolution v}
    (linked : store.linkDescription v entry = .ok result) (name : Digest) :
    name ∈ result.reached ↔ store.Reachable entry name := by
  obtain ⟨_, _, found, _, _, reached⟩ := built_of_description linked
  rw [reached]
  exact (coverage found).exactNames name

public theorem linkDescription_complete {entry : Digest} {d : ResolvedDescription}
    (valid : v.check = .ok ()) (bound : store.Describes entry d)
    (checks : d.checked v = true) :
    ∃ result, store.linkDescription v entry = .ok result ∧ result.instanceValue = d := by
  obtain ⟨result, walked, chosen⟩ := assemble_description_complete bound checks
  simp only [linkDescription, fromWalk, walked]
  split
  · rename_i failed
    rw [valid] at failed
    contradiction
  · rw [chosen]
    exact ⟨_, rfl, rfl⟩

public theorem resolveDescription_iff {entry : Digest} {d : ResolvedDescription} :
    store.resolveDescription v entry = some d ↔
      v.check = .ok () ∧ store.Describes entry d ∧ d.checked v = true := by
  constructor
  · unfold resolveDescription
    cases linked : store.linkDescription v entry with
    | error => simp [Except.toOption]
    | ok result =>
      intro found
      simp only [Except.toOption, Option.map_some, Option.some.injEq] at found
      subst d
      exact ⟨result.valid, describes_of_link linked, result.checked⟩
  · rintro ⟨valid, bound, checked⟩
    obtain ⟨result, linked, rfl⟩ := linkDescription_complete valid bound checked
    rw [resolveDescription, linked]
    rfl

/-- A root fixes the whole instance across requests. Matching only the public signature
would permit the two parties to refer to different descriptions. -/
public theorem Describes.checked_unique {entry : Digest} {a b : ResolvedDescription}
    (valid : v.check = .ok ()) (left : store.Describes entry a) (right : store.Describes entry b)
    (ca : a.checked v = true) (cb : b.checked v = true) : a = b := by
  have same := (resolveDescription_iff.mpr ⟨valid, left, ca⟩).symm.trans
    (resolveDescription_iff.mpr ⟨valid, right, cb⟩)
  exact Option.some.inj same

end Store

end Quod.Datum
