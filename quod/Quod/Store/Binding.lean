module

public import Quod.Datum.Resolved
public import Quod.Description.Linked
public import Quod.Store.Graph

/-!
# What it means to resolve a stored definition, package or protocol

This relation describes the answer independently of a traversal or a cache. It identifies
the open item and every parameter of every instance. Each child appears in its parent's
order and with exactly the leading arguments on the edge. Bindings form a finite tree
even when the store shares components.
-/

namespace Quod.Datum.Store

public section

mutual

/-- Reading a definition out of the store without changing its code or any bindings. -/
inductive Defines (store : Store) : Digest → Resolved → Prop where
  | bind {name : Digest} {item : Linked} {code : Def}
      {slots : List (Resolved × List Size)} {packages : List (ResolvedPackage × List Size)}
      (instanceAt : store.find name = some (.linked item))
      (body : store.find item.item = some (.definition code))
      (closed : item.protocols = [])
      (calls : BindsSlots store item.slots slots)
      (uses : BindsPackages store item.packages packages) :
      Defines store name (.mk code item.naturals item.families item.interfaces slots packages)

/-- Reading a package out of the same store. -/
inductive Provides (store : Store) : Digest → ResolvedPackage → Prop where
  | bind {name : Digest} {item : Linked} {code : Package}
      {slots : List (Resolved × List Size)} {packages : List (ResolvedPackage × List Size)}
      (instanceAt : store.find name = some (.linked item))
      (body : store.find item.item = some (.package code))
      (closed : item.protocols = [])
      (calls : BindsSlots store item.slots slots)
      (uses : BindsPackages store item.packages packages) :
      Provides store name (.mk code item.naturals item.families item.interfaces slots packages)

inductive BindsSlots (store : Store) : List Filler → List (Resolved × List Size) → Prop where
  | nil : BindsSlots store [] []
  | cons {edge : Filler} {code : Resolved} {edges : List Filler}
      {slots : List (Resolved × List Size)}
      (here : Defines store edge.item code) (rest : BindsSlots store edges slots) :
      BindsSlots store (edge :: edges) ((code, edge.leading) :: slots)

inductive BindsPackages (store : Store) :
    List Filler → List (ResolvedPackage × List Size) → Prop where
  | nil : BindsPackages store [] []
  | cons {edge : Filler} {code : ResolvedPackage} {edges : List Filler}
      {packages : List (ResolvedPackage × List Size)}
      (here : Provides store edge.item code) (rest : BindsPackages store edges packages) :
      BindsPackages store (edge :: edges) ((code, edge.leading) :: packages)

end

mutual

/-- Read the single, ordered protocol environment before any role is chosen. -/
inductive Describes (store : Store) : Digest → ResolvedDescription → Prop where
  | bind {name : Digest} {item : Linked} {source : Description}
      {slots : List (Resolved × List Size)} {packages : List (ResolvedPackage × List Size)}
      {protocols : List (ResolvedDescription × List Size)}
      (instanceAt : store.find name = some (.linked item))
      (body : store.find item.item = some (.description source))
      (calls : BindsSlots store item.slots slots)
      (uses : BindsPackages store item.packages packages)
      (children : BindsProtocols store item.protocols protocols) :
      Describes store name
        (.mk source item.naturals item.families item.interfaces slots packages protocols)

inductive BindsProtocols (store : Store) :
    List Filler → List (ResolvedDescription × List Size) → Prop where
  | nil : BindsProtocols store [] []
  | cons {edge : Filler} {code : ResolvedDescription} {edges : List Filler}
      {protocols : List (ResolvedDescription × List Size)}
      (here : Describes store edge.item code) (rest : BindsProtocols store edges protocols) :
      BindsProtocols store (edge :: edges) ((code, edge.leading) :: protocols)
end

end

variable {store : Store} {name : Digest}

private theorem accessible_item {item : Item} (source : store.find name = some item)
    (leaf : item.names = []) : Acc store.Dependency name := by
  constructor
  rintro child ⟨other, found, edge⟩
  rw [source] at found
  rw [← Option.some.inj found, leaf] at edge
  exact False.elim (List.not_mem_nil edge)
private theorem accessible_binding {item : Linked} (source : store.find name = some (.linked item))
    (body : Acc store.Dependency item.item)
    (calls : ∀ edge ∈ item.slots, Acc store.Dependency edge.item)
    (uses : ∀ edge ∈ item.packages, Acc store.Dependency edge.item)
    (children : ∀ edge ∈ item.protocols, Acc store.Dependency edge.item) :
    Acc store.Dependency name := by
  constructor
  rintro child ⟨other, found, edge⟩
  rw [source] at found
  rw [← Option.some.inj found] at edge
  simp only [Item.names, List.mem_cons, List.mem_map, List.mem_append] at edge
  rcases edge with rfl | ⟨filler, (slot | package) | protocol, rfl⟩
  · exact body
  · exact calls filler slot
  · exact uses filler package
  · exact children filler protocol

mutual

/-- A cycle cannot occur under any entry with a finite expansion. -/
public theorem Defines.accessible {name : Digest} {code : Resolved} (bound : store.Defines name code) :
    Acc store.Dependency name := by
  match bound with
  | .bind source body closed calls uses =>
    exact accessible_binding source (accessible_item body rfl)
      calls.accessible uses.accessible (by simp [closed])
termination_by structural bound

private theorem Provides.accessible {name : Digest} {code : ResolvedPackage} (bound : store.Provides name code) :
    Acc store.Dependency name := by
  match bound with
  | .bind source body closed calls uses =>
    exact accessible_binding source (accessible_item body rfl)
      calls.accessible uses.accessible (by simp [closed])
termination_by structural bound

private theorem BindsSlots.accessible {edges slots} (bound : store.BindsSlots edges slots) :
    ∀ edge ∈ edges, Acc store.Dependency edge.item := by
  match bound with
  | .nil => simp
  | .cons here rest =>
    exact List.forall_mem_cons.mpr ⟨here.accessible, rest.accessible⟩
termination_by structural bound

private theorem BindsPackages.accessible {edges packages}
    (bound : store.BindsPackages edges packages) : ∀ edge ∈ edges, Acc store.Dependency edge.item := by
  match bound with
  | .nil => simp
  | .cons here rest =>
    exact List.forall_mem_cons.mpr ⟨here.accessible, rest.accessible⟩
termination_by structural bound

end

/-- The whole protocol environment is finite, whether or not a given view uses a slot. -/
public theorem Describes.accessible {code} (bound : store.Describes name code) :
    Acc store.Dependency name := by
  refine Describes.rec
    (motive_1 := fun key _ _ => Acc store.Dependency key)
    (motive_2 := fun edges _ _ => ∀ edge ∈ edges, Acc store.Dependency edge.item)
    ?_ ?_ ?_ bound
  · intro _ _ _ _ _ _ source body calls uses _ children
    exact accessible_binding source (accessible_item body rfl)
      calls.accessible uses.accessible children
  · simp
  · intro _ _ _ _ _ _ here rest
    exact List.forall_mem_cons.mpr ⟨here, rest⟩

end Quod.Datum.Store
