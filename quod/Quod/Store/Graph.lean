module

public import Quod.Description.Description
public import Quod.Bytes.Digest
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# The dependencies of a stored item

Definitions, packages and descriptions are open. A linked item names its open item and the
linked fillers of its parameters. It carries its own leading naturals, over which it gives
families and the leading arguments of its fillers. A shared filler can occur at several
different arguments. The edge records the arguments.

A walk of the raw store gives two orders of the same items. The tag reads the first visits.
The linker builds an instance when the walk leaves it. It can then look up all its fillers
unless an edge closes a cycle. Walking is also useful on its own for inspecting cycles.
-/

namespace Quod.Datum

public section

/-- A linked item at leading naturals written over the naturals of the parent instance. -/
structure Filler where
  item : Digest
  leading : List Size

/-- An instance of an item, with its families and slots bound. -/
structure Linked where
  item : Digest
  /-- The naturals of the instance itself, which lead the item's. -/
  naturals : Nat
  /-- Written types over the instance's naturals, with a family's own arguments as the
  innermost public naturals. -/
  families : List Ty
  /-- What each parameter of the item's interfaces is bound to. -/
  interfaces : List (List OperationKey)
  slots : List Filler
  packages : List Filler
  protocols : List Filler

/-- What a store holds under a digest. -/
inductive Item where
  | definition (value : Def)
  | package (value : Package)
  | description (value : Description)
  | linked (value : Linked)

/-- Items by digest. -/
structure Store where
  items : List (Digest × Item)

/-- Human-readable names kept apart from the bytes of the items. -/
structure Names where
  entries : List (String × Digest)

/-- In order, a linked item names its open item, its slots, its packages and its called
descriptions. Other items name nothing. -/
@[expose] def Item.names : Item → List Digest
  | .linked value =>
    value.item :: (value.slots ++ value.packages ++ value.protocols).map (·.item)
  | _ => []

/-- A raw walk only requires a unique item under each *reached* name. -/
inductive GraphError where
  | missing (name : Digest)
  | duplicate (name : Digest)
  deriving BEq

/-- First visits in the order of the edges, and items in the order the walk leaves them. -/
structure Walk where
  reached : List Digest
  finished : List (Digest × Item)

end

namespace Store

/-- A missing key has no occurrence. A key with value `none` has more than one. -/
private abbrev Index := Std.HashMap Digest (Option Item)

private def record (entry : Digest × Item) (index : Index) : Index :=
  index.insert entry.1 (if index.contains entry.1 then none else some entry.2)

private def index (store : Store) : Index := store.items.foldr record ∅

/-- Only a unique occurrence of a name designates an item. -/
public def find (store : Store) (digest : Digest) : Option Item :=
  store.index[digest]?.join

private inductive Visit where
  | enter (name : Digest)
  | leave (name : Digest) (item : Item)

private theorem smaller {remaining : Index} {name : Digest} {item : Item}
    (found : remaining[name]? = some (some item)) :
    (remaining.erase name).size < remaining.size := by
  have member : name ∈ remaining := Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  have nonempty := Std.HashMap.isEmpty_eq_false_iff_exists_mem.mpr ⟨name, member⟩
  rw [Std.HashMap.isEmpty_eq_size_eq_zero] at nonempty
  rw [Std.HashMap.size_erase, ite_eq_left member]
  exact Nat.sub_lt (Nat.pos_of_ne_zero (by simpa using nonempty)) Nat.zero_lt_one

/-- Each first visit consumes one item. Every other step shortens the stack. Neither the
depth of a chain nor the number of edges has to be estimated by a caller. -/
private def visit (remaining : Index) (seen : Std.HashSet Digest) (pending : List Visit)
    (reached : List Digest) (finished : List (Digest × Item)) : Except GraphError Walk :=
  match pending with
  | [] => .ok ⟨reached.reverse, finished.reverse⟩
  | .leave name item :: rest =>
    visit remaining seen rest reached ((name, item) :: finished)
  | .enter name :: rest =>
    match _found : remaining[name]? with
    | none =>
      if seen.contains name then visit remaining seen rest reached finished
      else .error (.missing name)
    | some none => .error (.duplicate name)
    | some (some item) =>
      visit (remaining.erase name) (seen.insert name)
        (item.names.map Visit.enter ++ .leave name item :: rest) (name :: reached) finished
termination_by (remaining.size, pending.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · exact Prod.Lex.left _ _ (smaller _found)

/-- Walk only the component of an entry. The store can also hold unrelated items. -/
public def walk (store : Store) (entry : Digest) : Except GraphError Walk :=
  visit store.index ∅ [.enter entry] [] []

/-- A walk and its companion lookups can share one index. In particular a batch of
role requests needs the names on protocol edges of the same store that was walked. -/
public structure Indexed (store : Store) where private mk ::
  read : Digest → Option Item
  walk : Digest → Except GraphError Walk
  read_eq : ∀ name, read name = store.find name
  walk_eq : ∀ name, walk name = store.walk name

public def indexed (store : Store) : Indexed store :=
  let table := store.index
  ⟨(fun name => table[name]?.join), (fun entry => visit table ∅ [.enter entry] [] []),
    fun _ => rfl, fun _ => rfl⟩

/-- First visits, including the entry. This raw inspection permits cycles. -/
@[expose] public def reach (store : Store) (entry : Digest) : Option (List Digest) :=
  (store.walk entry).toOption.map (·.reached)

/-! ## Independence of storage order -/

/-- The items under one name in the raw list, including any duplicates. -/
@[expose] public def occurrences (store : Store) (name : Digest) : List Item :=
  store.items.filterMap fun entry => if entry.1 == name then some entry.2 else none

private def classify : List Item → Option (Option Item)
  | [] => none
  | [item] => some (some item)
  | _ :: _ :: _ => some none

private theorem classify_cons (item : Item) (items : List Item) :
    classify (item :: items) =
      some (if (classify items).isSome then none else some item) := by
  match items with
  | [] | [_] | _ :: _ :: _ => rfl

private theorem lookup (store : Store) (name : Digest) :
    store.index[name]? = classify (store.occurrences name) := by
  unfold index occurrences
  induction store.items with
  | nil => simp [classify]
  | cons entry rest ih =>
    simp only [List.foldr_cons, record, Std.HashMap.getElem?_insert, List.filterMap_cons]
    by_cases same : entry.1 = name
    · simp only [same, beq_self_eq_true, ↓reduceIte, Std.HashMap.contains_eq_isSome_getElem?,
        ih, classify_cons]
    · simp [same, ih]

/-- Lookup succeeds exactly for a single occurrence, even if a second would have the
very same value. -/
public theorem find_eq_iff (store : Store) (name : Digest) (item : Item) :
    store.find name = some item ↔ store.occurrences name = [item] := by
  rw [find, lookup]
  match store.occurrences name with
  | [] | [_] | _ :: _ :: _ => simp [classify]

private theorem classify_perm {xs ys : List Item} (order : xs.Perm ys) :
    classify xs = classify ys := by
  induction order with
  | nil => rfl
  | cons _ _ ih => rw [classify_cons, classify_cons, ih]
  | swap => rfl
  | trans _ _ first second => exact first.trans second

/-! ## Coverage of a walk -/

/-- An edge from a parent to a dependency. Accessibility at a root says the dependency
chains below it are well founded, without restricting other components of the store. -/
@[expose] public def Dependency (store : Store) (child parent : Digest) : Prop :=
  ∃ item, store.find parent = some item ∧ child ∈ item.names

/-- A path starts at the entry and follows any number of named edges. No well-formedness
or acyclicity is assumed of the raw store. -/
public inductive Reachable (store : Store) (entry : Digest) : Digest → Prop where
  | root : Reachable store entry entry
  | edge {fromName toName : Digest} {item : Item} (path : Reachable store entry fromName)
      (found : store.find fromName = some item) (edge : toName ∈ item.names) :
      Reachable store entry toName

/-- Both orders contain exactly the reachable names, each once, and every item left by the
walk is uniquely identified in this store. -/
public structure Coverage (store : Store) (entry : Digest) (result : Walk) : Prop where
  once : result.reached.Nodup
  same : (result.finished.map Prod.fst).Perm result.reached
  exactNames : ∀ name, name ∈ result.reached ↔ store.Reachable entry name
  unique : ∀ pair ∈ result.finished, store.occurrences pair.1 = [pair.2]

/-- A name already reached, or on the stack to be visited. -/
private def covered (reached : List Digest) (pending : List Visit) (name : Digest) : Prop :=
  name ∈ reached ∨ Visit.enter name ∈ pending

/-- Entries waiting to be left, followed by those already left. -/
private def loaded (pending : List Visit) (finished : List (Digest × Item)) :
    List (Digest × Item) :=
  (pending.filterMap fun
    | .enter _ => none
    | .leave name item => some (name, item)) ++ finished

/-- The walk maintains a partial list of items keyed by distinct names. Every edge out of
that list and the entry itself are covered. Conversely every covered name has a path. -/
private structure Progress (store : Store) (entry : Digest) (remaining : Index)
    (seen : Std.HashSet Digest) (reached : List Digest) (known : Digest → Prop)
    (items : List (Digest × Item)) : Prop where
  once : reached.Nodup
  same : (items.map Prod.fst).Perm reached
  previous : ∀ name ∈ seen, name ∈ reached
  fresh : ∀ name item, remaining[name]? = some (some item) →
    store.find name = some item ∧ name ∉ reached
  root : known entry
  path : ∀ name, known name → store.Reachable entry name
  edges : ∀ pair ∈ items, store.find pair.1 = some pair.2 ∧ ∀ child ∈ pair.2.names, known child

variable {store : Store} {entry : Digest} {remaining : Index} {seen : Std.HashSet Digest}
  {reached : List Digest} {pending : List Visit} {finished : List (Digest × Item)}
  {known : Digest → Prop} {items : List (Digest × Item)}

/-- Leaving a node changes only the partition of the loaded items. Skipping a repeated
entry changes neither the items nor the set of covered names. -/
private theorem Progress.reorder (state : Progress store entry remaining seen reached known items)
    {known' : Digest → Prop} {items' : List (Digest × Item)}
    (names : ∀ name, known' name ↔ known name) (order : items'.Perm items) :
    Progress store entry remaining seen reached known' items' := by
  refine ⟨state.once, (order.map _).trans state.same, state.previous, state.fresh,
    (names _).mpr state.root, fun name h => state.path name ((names _).mp h), ?_⟩
  intro pair member
  obtain ⟨found, edges⟩ := state.edges pair (order.mem_iff.mp member)
  exact ⟨found, fun child h => (names _).mpr (edges child h)⟩

private theorem Progress.enter (state : Progress store entry remaining seen reached known items)
    {name : Digest} {item : Item} (found : remaining[name]? = some (some item))
    (here : known name) {known' : Digest → Prop} (names : ∀ key, known' key ↔
      known key ∨ key ∈ item.names) :
    Progress store entry (remaining.erase name) (seen.insert name) (name :: reached)
      known' ((name, item) :: items) := by
  obtain ⟨source, fresh⟩ := state.fresh name item found
  have keep : ∀ key, known key → known' key := fun key h => (names key).mpr (.inl h)
  refine ⟨List.nodup_cons.mpr ⟨fresh, state.once⟩, .cons _ state.same, ?_, ?_,
    keep _ state.root, ?_, ?_⟩
  · intro key member
    rw [Std.HashSet.mem_insert, beq_iff_eq] at member
    exact List.mem_cons.mpr (member.imp Eq.symm (state.previous _))
  · intro key value present
    rw [Std.HashMap.getElem?_erase] at present
    split at present
    · contradiction
    · rename_i different
      obtain ⟨lookup, untouched⟩ := state.fresh key value present
      exact ⟨lookup, fun mem => List.mem_cons.mp mem |>.elim
        (fun same => different (beq_iff_eq.mpr same.symm)) untouched⟩
  · intro key member
    exact (names key).mp member |>.elim (state.path key)
      (.edge (state.path name here) source)
  · intro pair member
    rcases List.mem_cons.mp member with rfl | old
    · exact ⟨source, fun child edge => (names child).mpr (.inr edge)⟩
    · obtain ⟨lookup, edges⟩ := state.edges pair old
      exact ⟨lookup, fun child edge => keep child (edges child edge)⟩

private theorem Progress.done (state : Progress store entry remaining seen reached
    (covered reached []) finished) : store.Coverage entry ⟨reached.reverse, finished.reverse⟩ := by
  have closed : ∀ name, covered reached [] name ↔ name ∈ reached := by simp [covered]
  refine ⟨(List.reverse_perm reached).nodup_iff.mpr state.once,
    ((List.reverse_perm finished).map _).trans
      (state.same.trans (List.reverse_perm reached).symm), ?_, ?_⟩
  · intro name
    simp only [List.mem_reverse]
    refine ⟨fun mem => state.path _ ((closed _).mpr mem), ?_⟩
    intro path
    induction path with
    | root => exact (closed _).mp state.root
    | edge _ found edge prior =>
      obtain ⟨pair, member, eq⟩ := List.mem_map.mp (state.same.mem_iff.mpr prior)
      obtain ⟨lookup, edges⟩ := state.edges pair member
      rw [eq, found] at lookup
      rw [← Option.some.inj lookup] at edges
      exact (closed _).mp (edges _ edge)
  · intro pair member
    exact (store.find_eq_iff _ _).mp (state.edges pair (List.mem_reverse.mp member)).1

/-- The order of first visits. Visiting a new name puts its dependencies before the
rest of the work. Leaving a node does not emit another name. -/
public inductive FirstVisits (store : Store) :
    List Digest → List Digest → List Digest → Prop where
  | done {seen : List Digest} : FirstVisits store [] seen seen.reverse
  | repeatName {name : Digest} {rest seen output : List Digest}
      (previous : name ∈ seen) (later : FirstVisits store rest seen output) :
      FirstVisits store (name :: rest) seen output
  | newName {name : Digest} {item : Item} {rest seen output : List Digest}
      (fresh : name ∉ seen) (found : store.find name = some item)
      (later : FirstVisits store (item.names ++ rest) (name :: seen) output) :
      FirstVisits store (name :: rest) seen output

/-- The order is determined by the listed dependencies and the starting frontier. -/
public theorem FirstVisits.unique {pending seen left right : List Digest}
    (first : store.FirstVisits pending seen left)
    (second : store.FirstVisits pending seen right) : left = right := by
  induction first generalizing right with
  | done => cases second; rfl
  | repeatName previous _ ih =>
    cases second with
    | repeatName _ later => exact ih later
    | newName fresh => exact (fresh previous).elim
  | newName fresh found _ ih =>
    cases second with
    | repeatName previous => exact (fresh previous).elim
    | newName _ other later =>
      rw [found] at other
      cases other
      exact ih later

private def waiting (pending : List Visit) : List Digest :=
  pending.filterMap fun
    | .enter name => some name
    | .leave .. => none

private theorem visit_coverage (remaining : Index) (seen : Std.HashSet Digest)
    (pending : List Visit) (reached : List Digest) (finished : List (Digest × Item))
    (state : Progress store entry remaining seen reached (covered reached pending)
      (loaded pending finished)) {result : Walk}
    (success : visit remaining seen pending reached finished = .ok result) :
    store.Coverage entry result ∧ store.FirstVisits (waiting pending) reached result.reached := by
  induction remaining, seen, pending, reached, finished using visit.induct with
  | case1 =>
    rw [visit] at success
    cases success
    exact ⟨state.done, .done⟩
  | case2 _ _ _ _ _ _ _ ih =>
    rw [visit] at success
    refine ih (state.reorder ?_ ?_) success
    · simp [covered]
    · exact List.perm_middle
  | case3 _ _ _ _ name _ absent done ih =>
    rw [visit, absent] at success
    simp only [done, ↓reduceIte] at success
    have visited := state.previous name (Std.HashSet.mem_iff_contains.mpr done)
    refine (ih ?_ success).imp_right (.repeatName visited)
    refine state.reorder ?_ (.refl _)
    intro key
    simp only [covered, List.mem_cons, Visit.enter.injEq]
    exact ⟨fun h => h.imp_right Or.inr, fun h => h.elim Or.inl fun remaining =>
      remaining.elim (fun eq => .inl (eq.symm ▸ visited)) Or.inr⟩
  | case4 _ _ _ _ _ _ absent unseen =>
    rw [visit, absent] at success
    simp [unseen] at success
  | case5 _ _ _ _ _ _ duplicate =>
    rw [visit, duplicate] at success
    contradiction
  | case6 _ _ _ finished name rest item found ih =>
    rw [visit, found] at success
    obtain ⟨source, fresh⟩ := state.fresh name item found
    refine (ih ?_ success).imp_right fun later =>
      FirstVisits.newName fresh source (by
        simpa [waiting, List.filterMap_map, Function.comp_def] using later)
    have next : loaded (item.names.map Visit.enter ++ .leave name item :: rest) finished =
        (name, item) :: loaded (.enter name :: rest) finished := by
      simp [loaded, List.filterMap_map, Function.comp_def]
    rw [next]
    refine state.enter found (.inr List.mem_cons_self) ?_
    intro key
    simp [covered, or_assoc, or_left_comm, or_comm]

private theorem walk_spec {result : Walk} (success : store.walk entry = .ok result) :
    store.Coverage entry result ∧ store.FirstVisits [entry] [] result.reached := by
  apply visit_coverage _ _ _ _ _ _ success
  refine ⟨.nil, .nil, by simp, ?_, .inr List.mem_cons_self, ?_, by simp [loaded]⟩
  · intro name item found
    exact ⟨by rw [find, found]; rfl, by simp⟩
  · intro name h
    simp [covered] at h
    exact h.symm ▸ Reachable.root

/-- Every successful walk has exact coverage, even in the presence of cycles or multiple
references to a single child. -/
public theorem coverage {result : Walk} (success : store.walk entry = .ok result) :
    store.Coverage entry result := (walk_spec success).1

/-- The list returned by the walk is in depth-first order. -/
public theorem first_visits {names : List Digest} (success : store.reach entry = some names) :
    store.FirstVisits [entry] [] names := by
  unfold reach at success
  cases found : store.walk entry with
  | error => simp [found, Except.toOption] at success
  | ok result =>
    simp [found, Except.toOption] at success
    exact success ▸ (walk_spec found).2

private theorem FirstVisits.prefix {pending seen output : List Digest}
    (order : store.FirstVisits pending seen output) : ∃ rest, output = seen.reverse ++ rest := by
  induction order with
  | done => exact ⟨[], (List.append_nil _).symm⟩
  | repeatName _ _ ih => exact ih
  | @newName name _ _ _ _ _ _ _ ih =>
    obtain ⟨rest, eq⟩ := ih
    exact ⟨name :: rest, by simpa using eq⟩

/-- The first visited name identifies the entry, including in a cyclic component. -/
public theorem reach_head {names : List Digest} (success : store.reach entry = some names) :
    names.head? = some entry := by
  cases first_visits success with
  | repeatName previous => cases previous
  | newName _ _ later =>
    obtain ⟨tail, rfl⟩ := later.prefix
    rfl

/-- The projection to first visits retains both uniqueness and exact path coverage. -/
public theorem reach_spec {names : List Digest} (success : store.reach entry = some names) :
    names.Nodup ∧ (∀ name, name ∈ names ↔ store.Reachable entry name) ∧
      ∀ name ∈ names, ∃ item, store.occurrences name = [item] := by
  unfold reach at success
  cases found : store.walk entry with
  | error => simp [found, Except.toOption] at success
  | ok result =>
    simp [found, Except.toOption] at success
    subst names
    have all := coverage found
    refine ⟨all.once, all.exactNames, ?_⟩
    intro name member
    obtain ⟨pair, listed, rfl⟩ := List.mem_map.mp (all.same.mem_iff.mpr member)
    exact ⟨pair.2, all.unique pair listed⟩

/-- A failed walk identifies a reachable name and gives the correct reason for
refusing that name, even when the graph contains cycles. -/
public def Explains (store : Store) (entry : Digest) : GraphError → Prop
  | .missing name => store.Reachable entry name ∧ store.occurrences name = []
  | .duplicate name => store.Reachable entry name ∧ 2 ≤ (store.occurrences name).length

private theorem visit_error (remaining : Index) (seen : Std.HashSet Digest)
    (pending : List Visit) (reached : List Digest) (finished : List (Digest × Item))
    (current : ∀ key, remaining[key]? =
      if seen.contains key then none else store.index[key]?)
    (queued : ∀ key, Visit.enter key ∈ pending → store.Reachable entry key)
    {error : GraphError} (failed : visit remaining seen pending reached finished = .error error) :
    store.Explains entry error := by
  induction remaining, seen, pending, reached, finished using visit.induct with
  | case1 => simp [visit] at failed
  | case2 _ _ _ _ _ _ _ ih =>
    rw [visit] at failed
    exact ih current (fun key h => queued key (List.mem_cons_of_mem _ h)) failed
  | case3 _ _ _ _ _ _ absent done ih =>
    rw [visit, absent] at failed
    simp only [done, ↓reduceIte] at failed
    exact ih current (fun key h => queued key (List.mem_cons_of_mem _ h)) failed
  | case4 _ _ _ _ name _ absent unseen =>
    rw [visit, absent] at failed
    rw [ite_eq_right unseen] at failed
    cases failed
    refine ⟨queued name List.mem_cons_self, ?_⟩
    rw [current, ite_eq_right unseen, lookup] at absent
    cases occ : store.occurrences name with
    | nil => rfl
    | cons _ _ => rw [occ, classify_cons] at absent; contradiction
  | case5 _ _ _ _ name _ duplicate =>
    rw [visit, duplicate] at failed
    cases failed
    refine ⟨queued name List.mem_cons_self, ?_⟩
    rw [current, lookup] at duplicate
    split at duplicate
    · contradiction
    match occ : store.occurrences name with
    | [] | [_] => simp [occ, classify] at duplicate
    | _ :: _ :: _ => simp
  | case6 remaining seen _ _ name rest item found ih =>
    rw [visit, found] at failed
    refine ih ?_ ?_ failed
    · intro key
      by_cases equal : name = key
      · simp [equal]
      · simp [Std.HashMap.getElem?_erase, current, equal]
    · intro key h
      have source : store.find name = some item := by
        rw [current] at found
        split at found
        · contradiction
        rw [find, found]
        rfl
      simp at h
      exact h.elim (Reachable.edge (queued name List.mem_cons_self) source)
        (fun later => queued key (List.mem_cons_of_mem _ later))

public theorem walk_error {error : GraphError} (failed : store.walk entry = .error error) :
    store.Explains entry error := by
  apply visit_error _ _ _ _ _ _ _ failed
  · simp
  · intro key h
    simp at h
    exact h.symm ▸ Reachable.root

/-- The raw walk succeeds exactly when every reachable name occurs once. Only
linking will also require the absence of cycles and check the actual items. -/
public theorem reach_isSome_iff :
    (store.reach entry).isSome = true ↔
      ∀ name, store.Reachable entry name → ∃ item, store.find name = some item := by
  constructor
  · intro success name path
    obtain ⟨names, reached⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨_, order, unique⟩ := reach_spec reached
    obtain ⟨item, one⟩ := unique name ((order name).mpr path)
    exact ⟨item, (find_eq_iff store name item).mpr one⟩
  · intro closed
    unfold reach
    cases result : store.walk entry with
    | ok => rfl
    | error e =>
      have why := walk_error result
      cases e with
      | missing name =>
        obtain ⟨item, found⟩ := closed name why.1
        have empty := why.2
        rw [(find_eq_iff store name item).mp found] at empty
        contradiction
      | duplicate name =>
        obtain ⟨item, found⟩ := closed name why.1
        have many := why.2
        simp [(find_eq_iff store name item).mp found] at many

/-! ## Changing the store outside the rooted component -/

/-- Two stores may differ anywhere except at a name reachable from the entry. Even at
those names the raw occurrences may be listed in any order. -/
public def Agrees (left right : Store) (entry : Digest) : Prop :=
  ∀ name, left.Reachable entry name → (left.occurrences name).Perm (right.occurrences name)

/-- Reuse the same agreement at the root of any dependency. -/
public theorem Agrees.below {left right : Store} (same : left.Agrees right entry)
    {child : Digest} (path : left.Reachable entry child) : left.Agrees right child := by
  intro key next
  apply same
  induction next with
  | root => exact path
  | edge _ found edge prior => exact .edge prior found edge

private theorem occurrences_of_mem {items : List (Digest × Item)}
    (unique : (items.map Prod.fst).Nodup) {pair : Digest × Item} (here : pair ∈ items) :
    (Store.mk items).occurrences pair.1 = [pair.2] := by
  induction items with
  | nil => contradiction
  | cons first rest ih =>
    obtain ⟨fresh, once⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp here with rfl | later
    · simp only [occurrences, List.filterMap_cons, beq_self_eq_true, ↓reduceIte]
      suffices (Store.mk rest).occurrences pair.1 = [] by
        exact congrArg (pair.2 :: ·) this
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro item there
      obtain ⟨other, member, equal⟩ := List.mem_filterMap.mp there
      apply fresh
      refine List.mem_map.mpr ⟨other, member, ?_⟩
      split at equal
      · exact beq_iff_eq.mp (by assumption)
      · contradiction
    · have different : first.1 ≠ pair.1 := fun equal =>
        fresh (List.mem_map.mpr ⟨pair, later, equal.symm⟩)
      simpa [occurrences, different] using ih once later

/-- The items left by a successful walk form a self-contained store. Looking up
any reached dependency in that store gives exactly the original occurrence. -/
public theorem Coverage.agrees {result : Walk} (all : store.Coverage entry result) :
    store.Agrees ⟨result.finished⟩ entry := by
  intro name path
  have reached := all.same.mem_iff.mpr ((all.exactNames name).mpr path)
  obtain ⟨pair, member, rfl⟩ := List.mem_map.mp reached
  rw [all.unique pair member, occurrences_of_mem (all.same.nodup_iff.mpr all.once) member]

/-- Two walks with identical first visits either agree on the entire component or
share a name that identifies different items in the two stores. -/
public theorem agrees_or_conflict {left right : Store} {names : List Digest}
    (one : left.reach entry = some names) (two : right.reach entry = some names) :
    left.Agrees right entry ∨
    ∃ name ∈ names, ∃ x y, left.find name = some x ∧ right.find name = some y ∧ x ≠ y := by
  refine Classical.byContradiction fun neither => neither (.inl ?_)
  intro name path
  obtain ⟨_, order, unique⟩ := reach_spec one
  have member := (order name).mpr path
  obtain ⟨x, atLeft⟩ := unique name member
  obtain ⟨y, atRight⟩ := (reach_spec two).2.2 name member
  have eq : x = y := by
    refine Classical.byContradiction fun differs => ?_
    exact neither (.inr ⟨name, member, x, y, (left.find_eq_iff name x).mpr atLeft,
      (right.find_eq_iff name y).mpr atRight, differs⟩)
  rw [atLeft, atRight, eq]

private theorem visit_eq (allowed : Digest → Prop) (left right : Index)
    (seen : Std.HashSet Digest) (pending : List Visit) (reached : List Digest)
    (finished : List (Digest × Item))
    (same : ∀ name, allowed name → left[name]? = right[name]?)
    (next : ∀ name, Visit.enter name ∈ pending → allowed name)
    (closed : ∀ name item, allowed name → left[name]? = some (some item) →
      ∀ child ∈ item.names, allowed child) :
    visit left seen pending reached finished = visit right seen pending reached finished := by
  induction left, seen, pending, reached, finished using visit.induct generalizing right with
  | case1 => rw [visit, visit]
  | case2 _ _ _ _ _ _ _ ih =>
    rw [visit, visit]
    exact ih right same (fun key h => next key (List.mem_cons_of_mem _ h)) closed
  | case3 _ _ _ _ name _ absent done ih =>
    rw [visit, visit, ← same name (next name List.mem_cons_self), absent]
    simpa only [done, ↓reduceIte] using
      ih right same (fun key h => next key (List.mem_cons_of_mem _ h)) closed
  | case4 _ _ _ _ name _ absent unseen =>
    rw [visit, visit, ← same name (next name List.mem_cons_self), absent]
    simp [unseen]
  | case5 _ _ _ _ name _ duplicate =>
    rw [visit, visit, ← same name (next name List.mem_cons_self), duplicate]
  | case6 _ _ _ _ name _ item found ih =>
    have here := next name List.mem_cons_self
    rw [visit, visit, ← same name here, found]
    apply ih
    · intro key included
      rw [Std.HashMap.getElem?_erase, Std.HashMap.getElem?_erase, same key included]
    · intro key queued
      simp at queued
      exact queued.elim (closed name item here found key)
        (fun h => next key (List.mem_cons_of_mem _ h))
    · intro key value inside present
      rw [Std.HashMap.getElem?_erase] at present
      split at present
      · contradiction
      · exact closed key value inside present

/-- Only the names reached from the entry influence the walk or its first error. -/
public theorem walk_eq {left right : Store} (same : left.Agrees right entry) :
    left.walk entry = right.walk entry := by
  apply visit_eq (left.Reachable entry)
  · intro name path
    rw [lookup, lookup]
    exact classify_perm (same name path)
  · intro name member
    simp at member
    exact member.symm ▸ Reachable.root
  · intro name item path present child edge
    exact .edge path (by rw [find, present]; rfl) edge

public theorem agrees_of_perm {left right : Store} (order : left.items.Perm right.items)
    (entry : Digest) : left.Agrees right entry :=
  fun _ _ => List.Perm.filterMap _ order

/-- The two orders, or the first error, are independent of how the store lists items. -/
public theorem walk_perm {left right : Store} (order : left.items.Perm right.items)
    (entry : Digest) : left.walk entry = right.walk entry :=
  walk_eq (agrees_of_perm order entry)

public theorem reach_perm {left right : Store} (order : left.items.Perm right.items)
    (entry : Digest) : left.reach entry = right.reach entry := by
  rw [reach, reach, walk_perm order]

/-! ## Order of dependencies in a closed acyclic component -/

/-- Starting with no cached results, each item finds its dependencies among the
items that precede it. This applies to all kinds of stored items. -/
public inductive InOrder : List (Digest × Item) → Prop where
  | nil : InOrder []
  | snoc {before : List (Digest × Item)} {name : Digest} {item : Item}
      (earlier : InOrder before)
      (ready : ∀ child ∈ item.names, child ∈ before.map Prod.fst) :
      InOrder (before ++ [(name, item)])

variable {name parent child : Digest} {item : Item}

public theorem Reachable.next (path : store.Reachable entry parent)
    (edge : store.Dependency child parent) : store.Reachable entry child := by
  obtain ⟨_, found, here⟩ := edge
  exact .edge path found here

private theorem Reachable.prepend (edge : store.Dependency parent entry)
    (path : store.Reachable parent child) : store.Reachable entry child := by
  induction path with
  | root => exact Reachable.root.next edge
  | edge _ found step prior => exact .edge prior found step

private theorem Reachable.first (path : store.Reachable parent child) :
    parent = child ∨ ∃ first, store.Dependency first parent ∧ store.Reachable first child := by
  induction path with
  | root => exact .inl rfl
  | edge _ found step prior =>
    rcases prior with rfl | ⟨first, edge, later⟩
    · exact .inr ⟨_, ⟨_, found, step⟩, .root⟩
    · exact .inr ⟨first, edge, .edge later found step⟩

private theorem no_return (acyclic : Acc store.Dependency name) :
    ∀ other, store.Dependency other name → ¬ store.Reachable other name := by
  induction acyclic with
  | intro name _ ih =>
    intro other edge path
    rcases path.first with rfl | ⟨first, step, later⟩
    · exact ih _ edge _ edge .root
    · exact ih _ edge _ step (later.next edge)

public theorem Reachable.accessible (path : store.Reachable entry name)
    (acyclic : Acc store.Dependency entry) : Acc store.Dependency name := by
  induction path with
  | root => exact acyclic
  | edge _ found step prior => exact prior.inv ⟨_, found, step⟩

/-- An enter promises a future result. A leave requires all its children to have
been promised. No outstanding enter can lead back to an enclosing leave. -/
private def Ready (store : Store) (entry : Digest) : List Digest → List Visit → Prop
  | _, [] => True
  | done, .enter key :: rest =>
    store.Reachable entry key ∧
      (∀ ancestor body, .leave ancestor body ∈ rest → ¬ store.Reachable key ancestor) ∧
      Ready store entry (key :: done) rest
  | done, .leave key body :: rest =>
    (∀ dep ∈ body.names, dep ∈ done) ∧ Ready store entry (key :: done) rest

variable {done more : List Digest}

private theorem Ready.weaken (state : Ready store entry done pending)
    (adds : ∀ key ∈ done, key ∈ more) : Ready store entry more pending := by
  induction pending generalizing done more with
  | nil => trivial
  | cons head rest ih =>
    cases head with
    | enter key =>
      rw [Ready] at state ⊢
      refine ⟨state.1, state.2.1, ih state.2.2 fun d h => ?_⟩
      exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (adds d))
    | leave key body =>
      rw [Ready] at state ⊢
      refine ⟨fun d h => adds d (state.1 d h), ih state.2 fun d h => ?_⟩
      exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (adds d))

private theorem Ready.queue (edges : List Digest)
    (paths : ∀ key ∈ edges, store.Reachable entry key)
    (apart : ∀ key ∈ edges, ∀ ancestor body, .leave ancestor body ∈ pending →
      ¬ store.Reachable key ancestor)
    (after : Ready store entry (edges ++ done) pending) :
    Ready store entry done (edges.map Visit.enter ++ pending) := by
  induction edges generalizing done with
  | nil => exact after
  | cons key rest ih =>
    rw [List.forall_mem_cons] at paths apart
    simp only [List.map_cons, List.cons_append, Ready]
    refine ⟨paths.1, ?_, ih paths.2 apart.2 (after.weaken ?_)⟩
    · intro ancestor body inside
      exact apart.1 ancestor body (by simpa using inside)
    · intro d member
      simpa [or_left_comm] using member

private theorem Ready.expand (state : Ready store entry done (.enter name :: pending))
    (acyclic : Acc store.Dependency entry) (found : store.find name = some item) :
    Ready store entry done (item.names.map Visit.enter ++ .leave name item :: pending) := by
  rw [Ready] at state
  refine Ready.queue _ (fun _ member => .edge state.1 found member) ?_ ?_
  · intro key here ancestor body leave
    have edge : store.Dependency key name := ⟨item, found, here⟩
    rcases List.mem_cons.mp leave with here | later
    · cases here
      exact no_return (state.1.accessible acyclic) _ edge
    · exact fun path => state.2.1 ancestor body later (path.prepend edge)
  · rw [Ready]
    refine ⟨fun _ h => List.mem_append_left _ h, state.2.2.weaken ?_⟩
    intro d member
    exact List.mem_cons.mpr ((List.mem_cons.mp member).imp_right (List.mem_append_right _))

/-- Each reachable name is still available by lookup, currently on the stack, or
already recorded. The latter two cases both have their name in the visited set. -/
private def Available (store : Store) (entry : Digest) (remaining : Index)
    (seen : Std.HashSet Digest) (pending : List Visit) (done : List Digest) : Prop :=
  ∀ key, store.Reachable entry key →
    (∃ item, remaining[key]? = some (some item) ∧ store.find key = some item) ∨
    (remaining[key]? = none ∧ key ∈ seen ∧
      (key ∈ done ∨ ∃ item, .leave key item ∈ pending))

private theorem Available.leave
    (haveAll : Available store entry remaining seen (.leave name item :: pending) done) :
    Available store entry remaining seen pending (name :: done) := by
  intro key reachable
  refine (haveAll key reachable).imp_right fun ⟨gone, visited, status⟩ =>
    ⟨gone, visited, ?_⟩
  rcases status with earlier | ⟨other, waiting⟩
  · exact .inl (List.mem_cons_of_mem _ earlier)
  rcases List.mem_cons.mp waiting with here | later
  · cases here
    exact .inl List.mem_cons_self
  · exact .inr ⟨_, later⟩

private theorem Available.skip
    (haveAll : Available store entry remaining seen (.enter name :: pending) done) :
    Available store entry remaining seen pending done := by
  simpa [Available] using haveAll

private theorem Available.enter
    (haveAll : Available store entry remaining seen (.enter name :: pending) done)
    (item : Item) : Available store entry (remaining.erase name) (seen.insert name)
      (item.names.map Visit.enter ++ .leave name item :: pending) done := by
  intro key reachable
  by_cases same : name = key
  · subst key
    exact .inr ⟨by simp, by simp, .inr ⟨item, List.mem_append_right _ List.mem_cons_self⟩⟩
  rw [Std.HashMap.getElem?_erase, ite_eq_right (by simpa using same)]
  refine (haveAll.skip key reachable).imp_right fun ⟨gone, visited, status⟩ =>
    ⟨gone, by simp [visited], status.imp_right ?_⟩
  rintro ⟨other, h⟩
  exact ⟨other, List.mem_append_right _ (List.mem_cons_of_mem _ h)⟩

private theorem visit_complete (acyclic : Acc store.Dependency entry)
    (remaining : Index) (seen : Std.HashSet Digest)
    (pending : List Visit) (reached : List Digest) (finished : List (Digest × Item))
    (haveAll : Available store entry remaining seen pending (finished.map Prod.fst))
    (ready : Ready store entry (finished.map Prod.fst) pending)
    (ordered : InOrder finished.reverse) :
    ∃ result, visit remaining seen pending reached finished = .ok result ∧
      InOrder result.finished := by
  induction remaining, seen, pending, reached, finished using visit.induct with
  | case1 => exact ⟨_, by rw [visit], ordered⟩
  | case2 _ _ _ finished name item _ ih =>
    rw [visit]
    rw [Ready] at ready
    refine ih haveAll.leave ready.2 ?_
    rw [List.reverse_cons]
    exact ordered.snoc (by simpa using ready.1)
  | case3 _ _ _ _ name _ absent done ih =>
    rw [visit, absent]
    simp only [done, ↓reduceIte]
    rw [Ready] at ready
    obtain ⟨_, _, before | ⟨body, active⟩⟩ := (haveAll name ready.1).resolve_left
      (by simp [absent])
    · apply ih haveAll.skip (ready.2.2.weaken ?_) ordered
      intro d member
      exact (List.mem_cons.mp member).elim (fun same => same.symm ▸ before) id
    · have inRest := (List.mem_cons.mp active).resolve_left (by simp)
      exact (ready.2.1 name body inRest .root).elim
  | case4 _ _ _ _ name _ absent unseen =>
    rw [Ready] at ready
    obtain ⟨_, visited, _⟩ := (haveAll name ready.1).resolve_left (by simp [absent])
    exact (unseen (Std.HashSet.mem_iff_contains.mp visited)).elim
  | case5 _ _ _ _ name _ duplicate =>
    rw [Ready] at ready
    have possible := haveAll name ready.1
    simp [duplicate] at possible
  | case6 _ _ _ _ name _ item found ih =>
    have path := ready
    rw [Ready] at path
    obtain ⟨other, raw, source⟩ := (haveAll name path.1).resolve_right (by simp [found])
    rw [found, Option.some.injEq, Option.some.injEq] at raw
    subst other
    rw [visit, found]
    exact ih (haveAll.enter item) (ready.expand acyclic source) ordered

/-- A closed well-founded component admits a walk, and the order of completion
puts every dependency before its parent. An unrelated cycle is immaterial. -/
public theorem walk_complete (closed : ∀ key, store.Reachable entry key →
    ∃ item, store.find key = some item) (acyclic : Acc store.Dependency entry) :
    ∃ result, store.walk entry = .ok result ∧ InOrder result.finished := by
  refine visit_complete acyclic _ _ _ _ _ ?_ ?_ .nil
  · intro name path
    obtain ⟨body, found⟩ := closed name path
    refine .inl ⟨body, ?_, found⟩
    rw [find] at found
    cases atName : store.index[name]? with
    | none => simp [atName] at found
    | some value =>
      rw [atName] at found
      exact congrArg some found
  · simp [Ready, Reachable.root]

end Store

end Quod.Datum
