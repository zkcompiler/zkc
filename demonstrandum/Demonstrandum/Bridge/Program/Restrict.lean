module

public import Quod.Description.Role
public import Quod.Datum.Check.Code
public import Demonstrandum.Semantics.Least
public import Demonstrandum.Semantics.Steps
public import Demonstrandum.Semantics.Checked.Effects
import Demonstrandum.Semantics.PackageStep
import Demonstrandum.Semantics.Checked.EffectBound

/-!
# The meaning of a program restricted to what it reaches

The program of a role is the projected program restricted to the slots and packages that it
reaches and to the declarations that it then mentions, at every level of the tree
(`Quod.Datum.Resolved.restrict`). The law here is that the restriction keeps the meaning: for code
in hand that is checked in the vocabulary of an interpretation, the restricted code has the meaning
of the code (`meaning_restrict`). So a theorem about the meaning of a projected program is one about
the meaning of the role's program, and the other way round; and a role's program is equal as data
after an edit of a slot that the role does not reach.

The law needs the check, and of the check two things about each instance in the tree. It has as many
fillers as its definition has slots and packages: code whose definition declares fewer slots
than it has fillers calls a filler that the restriction does not keep, since what is kept is
counted by the definition. The run of the full code calls the filler there, and the run of
the restricted code ends with a fault. And the vocabulary of the interpretation holds the header:
where it does not, the run of the full code ends with a fault, and the restricted code, whose header
has fewer declarations, may run. That what an instance binds fits its header
(`Quod.Datum.Header.fits`) says the first and not the second.

The proof goes with the interpreter. Renamed code runs under an environment that gives each
slot and package that the code reaches, at its new position, what the other environment
gives at the old one, and then the two runs are one (`Environment.Renamed`); the meanings of
the fillers kept are the meanings of the fillers, by the law at each filler. A proof rewrites
by one step of the interpreter (`Demonstrandum.Semantics.Steps`) and does not unfold it.

A role's program then performs only the operations of its interface, at every interpretation,
naturals and arguments (`Demonstrandum.ResolvedDescription.roleProgram_only`), as the projected
program does.
-/

namespace Demonstrandum

open Quod.Datum

public section

/-! ## The positions kept -/

/-- A position is kept where it is below the count and reached. -/
theorem mem_keptPositions {count position : Nat} {reached : List Nat} :
    position ∈ keptPositions count reached ↔ position < count ∧ position ∈ reached := by
  simp [keptPositions, List.mem_filter, List.mem_range]

/-- The items at positions below their number, picked: the item at each position in turn. -/
theorem getElem?_pickPositions {α : Type} {items : List α} :
    (kept : List Nat) → (∀ position ∈ kept, position < items.length) → (index : Nat) →
      (pickPositions kept items)[index]? = kept[index]?.bind (items[·]?)
  | [], _, _ => rfl
  | position :: rest, below, index => by
    have here : position < items.length := below position List.mem_cons_self
    have later : ∀ other ∈ rest, other < items.length :=
      fun other mem => below other (List.mem_cons_of_mem _ mem)
    simp only [pickPositions, List.filterMap_cons, List.getElem?_eq_getElem here]
    cases index with
    | zero => simp
    | succ index =>
      simpa [pickPositions] using getElem?_pickPositions rest later index

/-- The items picked at the positions kept are as many as the positions kept. -/
theorem length_pickPositions {α : Type} {items : List α} :
    (kept : List Nat) → (∀ position ∈ kept, position < items.length) →
      (pickPositions kept items).length = kept.length
  | [], _ => rfl
  | position :: rest, below => by
    have here : position < items.length := below position List.mem_cons_self
    simp only [pickPositions, List.filterMap_cons, List.getElem?_eq_getElem here,
      List.length_cons]
    exact congrArg (· + 1) (length_pickPositions rest
      fun other mem => below other (List.mem_cons_of_mem _ mem))

/-- A reached position, renamed to its position among the kept ones, picks the item at the
position: where it is below the count, it is kept; where it is not, it is renamed past the
last one kept, and there is no item at either. -/
theorem getElem?_pickPositions_idxOf {α : Type} {items : List α} {count position : Nat}
    {reached : List Nat} (length : items.length = count) (mem : position ∈ reached) :
    (pickPositions (keptPositions count reached) items)[
        (keptPositions count reached).idxOf position]? = items[position]? := by
  have below : ∀ other ∈ keptPositions count reached, other < items.length :=
    fun other kept => length ▸ (mem_keptPositions.mp kept).1
  by_cases inRange : position < count
  · have kept : position ∈ keptPositions count reached := mem_keptPositions.mpr ⟨inRange, mem⟩
    rw [getElem?_pickPositions _ below,
      List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem kept), List.getElem_idxOf]
    rfl
  · have dropped : position ∉ keptPositions count reached :=
      fun kept => inRange (mem_keptPositions.mp kept).1
    rw [List.idxOf_eq_length dropped, List.getElem?_eq_none
      (by rw [length_pickPositions _ below]), List.getElem?_eq_none (by omega)]

/-- Picking commutes with a function of each item. -/
theorem pickPositions_map {α β : Type} (kept : List Nat) (items : List α) (f : α → β) :
    pickPositions kept (items.map f) = (pickPositions kept items).map f := by
  simp only [pickPositions, List.getElem?_map]
  induction kept with
  | nil => rfl
  | cons position rest step =>
    cases found : items[position]? with
    | none => simp [found, step]
    | some item => simp [found, step]

/-! ## What code reaches, by parts -/

theorem Reached.mem_append_slots {first second : Reached} {position : Nat} :
    position ∈ (first.append second).slots ↔ position ∈ first.slots ∨ position ∈ second.slots :=
  List.mem_append

theorem Reached.mem_append_packages {first second : Reached} {position : Nat} :
    position ∈ (first.append second).packages ↔
      position ∈ first.packages ∨ position ∈ second.packages :=
  List.mem_append

/-- What one of some bodies reaches, they reach. -/
theorem Body.reached_subset_reachedAll {body : Body} :
    {bodies : List Body} → body ∈ bodies →
      (∀ position ∈ body.reached.slots, position ∈ (Body.reachedAll bodies).slots) ∧
        ∀ position ∈ body.reached.packages, position ∈ (Body.reachedAll bodies).packages
  | [], mem => absurd mem List.not_mem_nil
  | first :: rest, mem => by
    simp only [Body.reachedAll, Reached.mem_append_slots, Reached.mem_append_packages]
    rcases List.mem_cons.mp mem with same | later
    · subst same
      exact ⟨fun _ found => .inl found, fun _ found => .inl found⟩
    · obtain ⟨slots, packages⟩ := Body.reached_subset_reachedAll later
      exact ⟨fun position found => .inr (slots position found),
        fun position found => .inr (packages position found)⟩

/-- Renaming keeps the number of bodies, which a branch reads. -/
theorem Body.length_renameCalleesAll (slot package : Nat → Nat) :
    (bodies : List Body) → (Body.renameCalleesAll slot package bodies).length = bodies.length
  | [] => rfl
  | _ :: rest => by
    simp only [Body.renameCalleesAll, List.length_cons, Body.length_renameCalleesAll _ _ rest]

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-! ## Renamed code under the environment of what is kept -/

/-- An environment for code renamed by `slot` and `package`, against one for the code: the
same families, and at the new position of each slot and package that the code reaches what
the other gives at the old one. -/
structure Environment.Renamed (slot package : Nat → Nat) (reached : Reached)
    (left right : Environment I) : Prop where
  families : right.families = left.families
  slots : ∀ position ∈ reached.slots, right.slots[slot position]? = left.slots[position]?
  packages : ∀ position ∈ reached.packages,
    right.packages[package position]? = left.packages[position]?

namespace Environment.Renamed

variable {slot package : Nat → Nat} {reached : Reached} {left right : Environment I}

/-- What is renamed for code is renamed for any part of it. -/
theorem part {whole part : Reached}
    (slots : ∀ position ∈ part.slots, position ∈ whole.slots)
    (packages : ∀ position ∈ part.packages, position ∈ whole.packages)
    (renamed : Renamed slot package whole left right) : Renamed slot package part left right :=
  ⟨renamed.families, fun position found => renamed.slots position (slots position found),
    fun position found => renamed.packages position (packages position found)⟩

theorem first {one two : Reached} (renamed : Renamed slot package (one.append two) left right) :
    Renamed slot package one left right :=
  renamed.part (fun _ found => Reached.mem_append_slots.mpr (.inl found))
    (fun _ found => Reached.mem_append_packages.mpr (.inl found))

theorem second {one two : Reached} (renamed : Renamed slot package (one.append two) left right) :
    Renamed slot package two left right :=
  renamed.part (fun _ found => Reached.mem_append_slots.mpr (.inr found))
    (fun _ found => Reached.mem_append_packages.mpr (.inr found))

/-- An expression reads the families of an environment and nothing else of it. -/
theorem expression (renamed : Renamed slot package reached left right)
    (naturals indices : List Nat) (values : List (Val I.carrier)) (value : Expression) :
    evalExpression I right naturals indices values value =
      evalExpression I left naturals indices values value := by
  cases value <;> simp only [evalExpression, renamed.families]

/-- An operation reads the families of an environment and nothing else of it. -/
theorem operation (renamed : Renamed slot package reached left right)
    (naturals indices : List Nat) (values : List (Val I.carrier)) (key : OperationKey)
    (statics : StaticArgs) (arguments : List Nat) :
    evalOperation I right naturals indices values key statics arguments =
      evalOperation I left naturals indices values key statics arguments := by
  simp only [evalOperation, renamed.families]

mutual

/-- A renamed statement runs as the statement. -/
theorem statement (naturals : List Nat) :
    (code : Statement) → Renamed slot package code.reached left right →
    ∀ indices values, evalStatement I right naturals (code.renameCallees slot package)
      indices values = evalStatement I left naturals code indices values
  | .compute type value, renamed, indices, values => by
    simp only [Statement.renameCallees]
    rw [evalStatement_compute, evalStatement_compute,
      renamed.expression naturals indices values value]
  | .call type position given arguments, renamed, indices, values => by
    simp only [Statement.renameCallees]
    rw [evalStatement_call, evalStatement_call]
    have found := renamed.slots position (by simp [Statement.reached])
    simp only [callMeaning, found]
  | .op type key statics arguments, renamed, indices, values => by
    simp only [Statement.renameCallees]
    rw [evalStatement_op, evalStatement_op,
      renamed.operation naturals indices values key statics arguments]
  | .exit which, _, indices, values => by
    simp only [Statement.renameCallees]
    rw [evalStatement_exit, evalStatement_exit]
  | .branch type form subject arms, renamed, indices, values => by
    simp only [Statement.renameCallees]
    rw [evalStatement_branch, evalStatement_branch, Body.length_renameCalleesAll]
    congr 1
    funext position values
    exact arm naturals arms (by simpa [Statement.reached] using renamed) position indices values
  | .loop type bound carried initial over item inner, renamed, indices, values => by
    simp only [Statement.renameCallees]
    rw [evalStatement_loop, evalStatement_loop]
    congr 1
    funext done after carried items
    exact body naturals inner (by simpa [Statement.reached] using renamed) _ _
  | .search type bound carried initial over result inner, renamed, indices, values => by
    simp only [Statement.renameCallees]
    rw [evalStatement_search, evalStatement_search]
    congr 1
    funext done after carried items
    exact body naturals inner (by simpa [Statement.reached] using renamed) _ _
  | .run type inner position given arguments state, renamed, indices, values => by
    simp only [Statement.renameCallees]
    have whole : Renamed slot package (Reached.append ⟨[], [position]⟩ inner.reached)
        left right := by simpa [Statement.reached] using renamed
    rw [evalStatement_run, evalStatement_run, body naturals inner whole.second indices values]
    have found := whole.packages position (by simp [Reached.append])
    simp only [runMeaning, found]
termination_by structural code => code

/-- A renamed body runs as the body. -/
theorem body (naturals : List Nat) :
    (code : Body) → Renamed slot package code.reached left right →
    ∀ indices values, evalBody I right naturals (code.renameCallees slot package)
      indices values = evalBody I left naturals code indices values
  | .mk code target, renamed, indices, values => by
    simp only [Body.renameCallees]
    rw [evalBody_mk, evalBody_mk]
    exact statements naturals code target (by simpa [Body.reached] using renamed) _ _
termination_by structural code => code

/-- Renamed statements run as the statements. -/
theorem statements (naturals : List Nat) :
    (code : List Statement) → (target : Nat) →
    Renamed slot package (Statement.reachedAll code) left right →
    ∀ indices values, evalStatements I right naturals
      (Statement.renameCalleesAll slot package code) target indices values =
        evalStatements I left naturals code target indices values
  | [], target, _, indices, values => by
    simp only [Statement.renameCalleesAll]
    rw [evalStatements_nil, evalStatements_nil]
  | first :: rest, target, renamed, indices, values => by
    have whole : Renamed slot package (Reached.append first.reached
        (Statement.reachedAll rest)) left right := by
      simpa [Statement.reachedAll] using renamed
    simp only [Statement.renameCalleesAll]
    rw [evalStatements_cons, evalStatements_cons,
      statement naturals first whole.first indices values]
    congr 1
    funext value
    exact statements naturals rest target whole.second _ _
termination_by structural code => code

/-- A renamed arm runs as the arm. -/
theorem arm (naturals : List Nat) :
    (arms : List Body) → Renamed slot package (Body.reachedAll arms) left right →
    ∀ position indices values, evalArm I right naturals
      (Body.renameCalleesAll slot package arms) position indices values =
        evalArm I left naturals arms position indices values
  | [], _, position, indices, values => by
    simp only [Body.renameCalleesAll]
    rw [evalArm_nil, evalArm_nil]
  | first :: rest, renamed, position, indices, values => by
    have whole : Renamed slot package (Reached.append first.reached
        (Body.reachedAll rest)) left right := by
      simpa [Body.reachedAll] using renamed
    simp only [Body.renameCalleesAll]
    cases position with
    | zero =>
      rw [evalArm_zero, evalArm_zero]
      exact body naturals first whole.first indices values
    | succ position =>
      rw [evalArm_succ, evalArm_succ]
      exact arm naturals rest whole.second position indices values
termination_by structural arms => arms

end

/-- The same renaming under the environment of an operation of a package: the families of the
operation follow those of the package in both. -/
theorem withFamilies (renamed : Renamed slot package reached left right)
    (extra : List (List Nat → GroundTy)) :
    Renamed slot package reached { left with families := left.families ++ extra }
      { right with families := right.families ++ extra } :=
  ⟨by simp only [renamed.families], renamed.slots, renamed.packages⟩

end Environment.Renamed

/-! ## A definition and a package restricted -/

/-- A definition restricted runs under the environment of what it keeps as it runs under its
own, where the vocabulary of the interpretation holds the definition's. -/
theorem eval_restrict {code : Def} {left right : Environment I}
    (held : vocabulary.holds code.vocabulary = true)
    (renamed : Environment.Renamed (code.keptSlots.idxOf ·) (code.keptPackages.idxOf ·)
      code.body.reached left right) :
    eval I right code.restrict = eval I left code := by
  rw [Def.restrict, eval_least]
  · funext naturals values
    simp only [eval, renamed.body naturals code.body]
  · exact held

/-- The body of an operation of a restricted package is the renamed body of the operation. -/
theorem Package.body?_restrict (code : Package) (key : OperationKey) :
    code.restrict.body? key = (code.body? key).map
      (·.renameCallees (code.keptSlots.idxOf ·) (code.keptPackages.idxOf ·)) := by
  simp only [Package.body?, Package.restrict, Package.least, List.find?_map, Option.map_map]
  rfl

/-- A package restricted installs under the environment of what it keeps the handler that it
installs under its own, where the vocabulary of the interpretation holds the package's. -/
theorem evalPackage_restrict {code : Package} {left right : Environment I}
    (held : vocabulary.holds code.vocabulary = true)
    (renamed : Environment.Renamed (code.keptSlots.idxOf ·) (code.keptPackages.idxOf ·)
      code.reached left right) :
    evalPackage I right code.restrict = evalPackage I left code := by
  funext naturals values
  simp only [evalPackage, packageTableStep]
  have header : (vocabulary.holds code.restrict.vocabulary &&
      naturals.length == code.restrict.naturals &&
      values.length == code.restrict.parameters.length) =
      (vocabulary.holds code.vocabulary && naturals.length == code.naturals &&
        values.length == code.parameters.length) := by
    rw [show vocabulary.holds code.restrict.vocabulary = true from
      Vocabulary.holds_mentioned held _, held]
    rfl
  rw [header]
  split
  · congr 2
    funext operation
    congr 1
    funext state
    rw [Package.body?_restrict]
    refine tableStep_map _ (fun inner found => ?_) operation state
    have mem : inner ∈ code.operations.map (·.2) := by
      simp only [Package.body?, Option.map_eq_some_iff, List.find?_eq_some_iff_append] at found
      obtain ⟨entry, ⟨_, before, after, split, _⟩, rfl⟩ := found
      exact List.mem_map.mpr ⟨entry, by simp [split], rfl⟩
    obtain ⟨slots, packages⟩ := Body.reached_subset_reachedAll mem
    have part := (renamed.withFamilies operation.statics.families).part slots packages
    funext scope
    exact part.body (naturals ++ operation.naturals) inner _ _
  · rfl

/-! ## Code in hand restricted -/

/-- The meanings of what fills the slots, one function of each filler. -/
theorem meanings_eq_map (own : List Nat) :
    (slots : List (Resolved × List Size)) → meanings I own slots = slots.map fun filler =>
      fun given values =>
        match filler.2.mapM (sized own []) with
        | .ok sizes => meaning I filler.1 (sizes ++ given) values
        | .error which => exit which
  | [] => meanings_nil I own
  | (filler, leading) :: rest => by
    rw [meanings_cons, meanings_eq_map own rest]
    rfl

/-- The meanings of what fills the packages, one function of each filler. -/
theorem packageMeanings_eq_map (own : List Nat) :
    (packages : List (ResolvedPackage × List Size)) →
      packageMeanings I own packages = packages.map fun filler =>
        fun given values =>
          (filler.2.mapM (sized own [])).bind fun sizes =>
            packageMeaning I filler.1 (sizes ++ given) values
  | [] => packageMeanings_nil I own
  | (filler, leading) :: rest => by
    rw [packageMeanings_cons, packageMeanings_eq_map own rest]
    rfl

/-- The meanings of the fillers picked are the meanings picked. -/
theorem meanings_pickPositions (own kept : List Nat) (slots : List (Resolved × List Size)) :
    meanings I own (pickPositions kept slots) = pickPositions kept (meanings I own slots) := by
  rw [meanings_eq_map, meanings_eq_map, pickPositions_map]

/-- The meanings of the packages picked are the meanings picked. -/
theorem packageMeanings_pickPositions (own kept : List Nat)
    (packages : List (ResolvedPackage × List Size)) :
    packageMeanings I own (pickPositions kept packages) =
      pickPositions kept (packageMeanings I own packages) := by
  rw [packageMeanings_eq_map, packageMeanings_eq_map, pickPositions_map]

/-- An instance that fits its header has as many fillers as the header has slots and packages. -/
private theorem counts_of_fits {v : Vocabulary} {header : Header} {naturals : Nat}
    {families : List Ty} {interfaces : List (List OperationKey)}
    {slots : List (Resolved × List Size)} {packages : List (ResolvedPackage × List Size)}
    (fits : header.fits v naturals families interfaces slots packages = true) :
    slots.length = header.slots.length ∧ packages.length = header.packages.length := by
  simp only [Header.fits, Bool.and_eq_true, beq_iff_eq] at fits
  exact ⟨fits.1.1.1.2, fits.1.2⟩

/-- The environment of what a restricted instance keeps is renamed against its own. -/
private theorem renamed_of_counts {slotSignatures : List Signature}
    {packageSignatures : List PackageSignature} {reached : Reached}
    {families : List (List Nat → GroundTy)} {slots : List (Meaning I)}
    {packages : List (PackageMeaning I)}
    (slotCount : slots.length = slotSignatures.length)
    (packageCount : packages.length = packageSignatures.length) :
    Environment.Renamed
      ((keptPositions slotSignatures.length reached.slots).idxOf ·)
      ((keptPositions packageSignatures.length reached.packages).idxOf ·) reached
      ⟨families, slots, packages⟩
      ⟨families, pickPositions (keptPositions slotSignatures.length reached.slots) slots,
        pickPositions (keptPositions packageSignatures.length reached.packages) packages⟩ :=
  ⟨rfl, fun _ mem => getElem?_pickPositions_idxOf slotCount mem,
    fun _ mem => getElem?_pickPositions_idxOf packageCount mem⟩

section

variable (I) {statement : Bool}

mutual

/-- **The law of the restriction**: code in hand that is checked in the vocabulary of an
interpretation has the meaning of the code when it is restricted to what it reaches. -/
theorem meaning_restrict : {code : Resolved} → code.checked vocabulary statement = true →
    meaning I code.restrict = meaning I code
  | .mk code own families interfaces slots packages, checked => by
    simp only [Resolved.checked, Bool.and_eq_true] at checked
    obtain ⟨⟨⟨⟨held, _⟩, fits⟩, slotsChecked⟩, packagesChecked⟩ := checked
    obtain ⟨slotCount, packageCount⟩ := counts_of_fits fits
    funext given values
    simp only [Resolved.restrict]
    rw [meaning_mk, meaning_mk]
    split
    · rw [meanings_pickPositions, meanings_restrictAll slots slotsChecked,
        packageMeanings_pickPositions,
        packageMeanings_restrictPackages packages packagesChecked]
      refine congrFun (congrFun (eval_restrict held ?_) _) _
      exact renamed_of_counts (by rw [meanings_eq_map, List.length_map]; exact slotCount)
        (by rw [packageMeanings_eq_map, List.length_map]; exact packageCount)
    · rfl
termination_by structural code => code

/-- The same of a package in hand. -/
theorem packageMeaning_restrict : {code : ResolvedPackage} →
    code.checked vocabulary statement = true →
      packageMeaning I code.restrict = packageMeaning I code
  | .mk code own families interfaces slots packages, checked => by
    simp only [ResolvedPackage.checked, Bool.and_eq_true] at checked
    obtain ⟨⟨⟨⟨held, _⟩, fits⟩, slotsChecked⟩, packagesChecked⟩ := checked
    obtain ⟨slotCount, packageCount⟩ := counts_of_fits fits
    funext given values
    simp only [ResolvedPackage.restrict]
    rw [packageMeaning_mk, packageMeaning_mk]
    split
    · rw [meanings_pickPositions, meanings_restrictAll slots slotsChecked,
        packageMeanings_pickPositions,
        packageMeanings_restrictPackages packages packagesChecked]
      refine congrFun (congrFun (evalPackage_restrict held ?_) _) _
      exact renamed_of_counts (by rw [meanings_eq_map, List.length_map]; exact slotCount)
        (by rw [packageMeanings_eq_map, List.length_map]; exact packageCount)
    · rfl
termination_by structural code => code

/-- The meanings of checked fillers restricted are their meanings. -/
theorem meanings_restrictAll :
    (slots : List (Resolved × List Size)) → checkedAll vocabulary statement slots = true →
      ∀ own, meanings I own (restrictAll slots) = meanings I own slots
  | [], _, own => rfl
  | (filler, leading) :: rest, checked, own => by
    simp only [checkedAll, Bool.and_eq_true] at checked
    simp only [restrictAll]
    rw [meanings_cons, meanings_cons, meaning_restrict checked.1,
      meanings_restrictAll rest checked.2 own]
termination_by structural slots => slots

/-- The meanings of checked packages restricted are their meanings. -/
theorem packageMeanings_restrictPackages :
    (packages : List (ResolvedPackage × List Size)) →
      checkedPackages vocabulary statement packages = true →
        ∀ own, packageMeanings I own (restrictPackages packages) = packageMeanings I own packages
  | [], _, own => rfl
  | (filler, leading) :: rest, checked, own => by
    simp only [checkedPackages, Bool.and_eq_true] at checked
    simp only [restrictPackages]
    rw [packageMeanings_cons, packageMeanings_cons, packageMeaning_restrict checked.1,
      packageMeanings_restrictPackages rest checked.2 own]
termination_by structural packages => packages

end

end

end

public section

variable {v : Vocabulary}

/-! ## What the program of a role performs -/

/-- The program of a role performs only the operations of its interface: it is the restriction
of checked code, which has the code's meaning and its signature. -/
theorem ResolvedDescription.roleProgram_only (I : Interpretation v) {stage : ResolvedDescription}
    {request : Request} {role : Resolved} (found : stage.roleProgram? v request = some role)
    (naturals : List Nat) (arguments : List (Val I.carrier)) :
    Effects.Only role.signature.interface.keys (meaning I role naturals arguments) := by
  obtain ⟨projected, projects, rfl⟩ := ResolvedDescription.roleProgram_spec.mp found
  have checked := (ResolvedDescription.program_spec.mp projects).2
  rw [meaning_restrict I checked, Resolved.signature_restrict]
  exact Effects.of_checked I false projected checked naturals arguments

end

end Demonstrandum
