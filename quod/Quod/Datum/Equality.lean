module

public import Quod.Datum.Instance
public import Quod.Datum.Scheme

/-!
# Decidable equality of code, of goals and of instances

Whether two pieces of code in hand are equal is decided by evaluation, also in the kernel: a
statement about generated code names the code that generation gives by an equation that the
kernel decides. Two goals and two instances are compared in the same way, with the code that they
hold.
-/

namespace Quod.Datum

@[expose] public section

deriving instance DecidableEq for Expression
deriving instance DecidableEq for BranchForm

mutual

/-- Whether two statements are equal is decided. -/
def Statement.decEq : (first second : Statement) → Decidable (first = second)
  | .compute type value, .compute type' value' =>
    if same : type = type' ∧ value = value' then
      isTrue (by obtain ⟨rfl, rfl⟩ := same; rfl)
    else isFalse fun equal => by cases equal; exact same ⟨rfl, rfl⟩
  | .call type slot naturals arguments, .call type' slot' naturals' arguments' =>
    if same : type = type' ∧ slot = slot' ∧ naturals = naturals' ∧ arguments = arguments' then
      isTrue (by obtain ⟨rfl, rfl, rfl, rfl⟩ := same; rfl)
    else isFalse fun equal => by cases equal; exact same ⟨rfl, rfl, rfl, rfl⟩
  | .op type key statics arguments, .op type' key' statics' arguments' =>
    if same : type = type' ∧ key = key' ∧ statics = statics' ∧ arguments = arguments' then
      isTrue (by obtain ⟨rfl, rfl, rfl, rfl⟩ := same; rfl)
    else isFalse fun equal => by cases equal; exact same ⟨rfl, rfl, rfl, rfl⟩
  | .exit which, .exit which' =>
    if same : which = which' then isTrue (by rw [same])
    else isFalse fun equal => by cases equal; exact same rfl
  | .branch type form subject arms, .branch type' form' subject' arms' =>
    match Body.decEqAll arms arms' with
    | isTrue sameArms =>
      if same : type = type' ∧ form = form' ∧ subject = subject' then
        isTrue (by obtain ⟨rfl, rfl, rfl⟩ := same; rw [sameArms])
      else isFalse fun equal => by cases equal; exact same ⟨rfl, rfl, rfl⟩
    | isFalse apart => isFalse fun equal => by cases equal; exact apart rfl
  | .loop type bound state initial over item body,
    .loop type' bound' state' initial' over' item' body' =>
    match Body.decEq body body' with
    | isTrue sameBody =>
      if same : type = type' ∧ bound = bound' ∧ state = state' ∧ initial = initial' ∧
          over = over' ∧ item = item' then
        isTrue (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same; rw [sameBody])
      else isFalse fun equal => by cases equal; exact same ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | isFalse apart => isFalse fun equal => by cases equal; exact apart rfl
  | .search type bound state initial over result body,
    .search type' bound' state' initial' over' result' body' =>
    match Body.decEq body body' with
    | isTrue sameBody =>
      if same : type = type' ∧ bound = bound' ∧ state = state' ∧ initial = initial' ∧
          over = over' ∧ result = result' then
        isTrue (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same; rw [sameBody])
      else isFalse fun equal => by cases equal; exact same ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | isFalse apart => isFalse fun equal => by cases equal; exact apart rfl
  | .run type body package naturals arguments state,
    .run type' body' package' naturals' arguments' state' =>
    match Body.decEq body body' with
    | isTrue sameBody =>
      if same : type = type' ∧ package = package' ∧ naturals = naturals' ∧
          arguments = arguments' ∧ state = state' then
        isTrue (by obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same; rw [sameBody])
      else isFalse fun equal => by cases equal; exact same ⟨rfl, rfl, rfl, rfl, rfl⟩
    | isFalse apart => isFalse fun equal => by cases equal; exact apart rfl
  | .compute .., .call .. | .compute .., .op .. | .compute .., .exit ..
  | .compute .., .branch .. | .compute .., .loop .. | .compute .., .search ..
  | .compute .., .run ..
  | .call .., .compute .. | .call .., .op .. | .call .., .exit .. | .call .., .branch ..
  | .call .., .loop .. | .call .., .search .. | .call .., .run ..
  | .op .., .compute .. | .op .., .call .. | .op .., .exit .. | .op .., .branch ..
  | .op .., .loop .. | .op .., .search .. | .op .., .run ..
  | .exit .., .compute .. | .exit .., .call .. | .exit .., .op .. | .exit .., .branch ..
  | .exit .., .loop .. | .exit .., .search .. | .exit .., .run ..
  | .branch .., .compute .. | .branch .., .call .. | .branch .., .op ..
  | .branch .., .exit .. | .branch .., .loop .. | .branch .., .search ..
  | .branch .., .run ..
  | .loop .., .compute .. | .loop .., .call .. | .loop .., .op .. | .loop .., .exit ..
  | .loop .., .branch .. | .loop .., .search .. | .loop .., .run ..
  | .search .., .compute .. | .search .., .call .. | .search .., .op ..
  | .search .., .exit .. | .search .., .branch .. | .search .., .loop ..
  | .search .., .run ..
  | .run .., .compute .. | .run .., .call .. | .run .., .op .. | .run .., .exit ..
  | .run .., .branch .. | .run .., .loop .. | .run .., .search .. =>
    isFalse fun equal => by cases equal
termination_by structural first => first

/-- Whether two bodies are equal is decided. -/
def Body.decEq : (first second : Body) → Decidable (first = second)
  | .mk statements result, .mk statements' result' =>
    match Statement.decEqAll statements statements' with
    | isTrue sameStatements =>
      if same : result = result' then isTrue (by rw [sameStatements, same])
      else isFalse fun equal => by cases equal; exact same rfl
    | isFalse apart => isFalse fun equal => by cases equal; exact apart rfl
termination_by structural first => first

/-- Whether two lists of statements are equal is decided. -/
def Statement.decEqAll : (first second : List Statement) → Decidable (first = second)
  | [], [] => isTrue rfl
  | statement :: rest, statement' :: rest' =>
    match Statement.decEq statement statement', Statement.decEqAll rest rest' with
    | isTrue same, isTrue sameRest => isTrue (by rw [same, sameRest])
    | isFalse apart, _ => isFalse fun equal => by cases equal; exact apart rfl
    | _, isFalse apart => isFalse fun equal => by cases equal; exact apart rfl
  | [], _ :: _ | _ :: _, [] => isFalse fun equal => by cases equal
termination_by structural first => first

/-- Whether two lists of bodies are equal is decided. -/
def Body.decEqAll : (first second : List Body) → Decidable (first = second)
  | [], [] => isTrue rfl
  | body :: rest, body' :: rest' =>
    match Body.decEq body body', Body.decEqAll rest rest' with
    | isTrue same, isTrue sameRest => isTrue (by rw [same, sameRest])
    | isFalse apart, _ => isFalse fun equal => by cases equal; exact apart rfl
    | _, isFalse apart => isFalse fun equal => by cases equal; exact apart rfl
  | [], _ :: _ | _ :: _, [] => isFalse fun equal => by cases equal
termination_by structural first => first

end

instance : DecidableEq Statement := Statement.decEq
instance : DecidableEq Body := Body.decEq

deriving instance DecidableEq for Signature
deriving instance DecidableEq for PackageSignature
deriving instance DecidableEq for Header
deriving instance DecidableEq for Def
deriving instance DecidableEq for Package

mutual

/-- Whether two pieces of code in hand are equal is decided. -/
def Resolved.decEq : (first second : Resolved) → Decidable (first = second)
  | .mk code naturals families interfaces slots packages,
    .mk code' naturals' families' interfaces' slots' packages' =>
    match Resolved.decEqSlots slots slots', ResolvedPackage.decEqAll packages packages' with
    | isTrue sameSlots, isTrue samePackages =>
      if same : code = code' ∧ naturals = naturals' ∧ families = families' ∧
          interfaces = interfaces' then
        isTrue (by obtain ⟨rfl, rfl, rfl, rfl⟩ := same; rw [sameSlots, samePackages])
      else isFalse fun equal => by cases equal; exact same ⟨rfl, rfl, rfl, rfl⟩
    | isFalse apart, _ => isFalse fun equal => by cases equal; exact apart rfl
    | _, isFalse apart => isFalse fun equal => by cases equal; exact apart rfl
termination_by structural first => first

/-- Whether two packages in hand are equal is decided. -/
def ResolvedPackage.decEq : (first second : ResolvedPackage) → Decidable (first = second)
  | .mk code naturals families interfaces slots packages,
    .mk code' naturals' families' interfaces' slots' packages' =>
    match Resolved.decEqSlots slots slots', ResolvedPackage.decEqAll packages packages' with
    | isTrue sameSlots, isTrue samePackages =>
      if same : code = code' ∧ naturals = naturals' ∧ families = families' ∧
          interfaces = interfaces' then
        isTrue (by obtain ⟨rfl, rfl, rfl, rfl⟩ := same; rw [sameSlots, samePackages])
      else isFalse fun equal => by cases equal; exact same ⟨rfl, rfl, rfl, rfl⟩
    | isFalse apart, _ => isFalse fun equal => by cases equal; exact apart rfl
    | _, isFalse apart => isFalse fun equal => by cases equal; exact apart rfl
termination_by structural first => first

/-- Whether two lists of fillers of slots are equal is decided. -/
def Resolved.decEqSlots :
    (first second : List (Resolved × List Size)) → Decidable (first = second)
  | [], [] => isTrue rfl
  | (filler, leading) :: rest, (filler', leading') :: rest' =>
    match Resolved.decEq filler filler', Resolved.decEqSlots rest rest' with
    | isTrue same, isTrue sameRest =>
      if sameLeading : leading = leading' then isTrue (by rw [same, sameRest, sameLeading])
      else isFalse fun equal => by cases equal; exact sameLeading rfl
    | isFalse apart, _ => isFalse fun equal => by cases equal; exact apart rfl
    | _, isFalse apart => isFalse fun equal => by cases equal; exact apart rfl
  | [], _ :: _ | _ :: _, [] => isFalse fun equal => by cases equal
termination_by structural first => first

/-- Whether two lists of fillers of packages are equal is decided. -/
def ResolvedPackage.decEqAll :
    (first second : List (ResolvedPackage × List Size)) → Decidable (first = second)
  | [], [] => isTrue rfl
  | (filler, leading) :: rest, (filler', leading') :: rest' =>
    match ResolvedPackage.decEq filler filler', ResolvedPackage.decEqAll rest rest' with
    | isTrue same, isTrue sameRest =>
      if sameLeading : leading = leading' then isTrue (by rw [same, sameRest, sameLeading])
      else isFalse fun equal => by cases equal; exact sameLeading rfl
    | isFalse apart, _ => isFalse fun equal => by cases equal; exact apart rfl
    | _, isFalse apart => isFalse fun equal => by cases equal; exact apart rfl
  | [], _ :: _ | _ :: _, [] => isFalse fun equal => by cases equal
termination_by structural first => first

end

instance : DecidableEq Resolved := Resolved.decEq
instance : DecidableEq ResolvedPackage := ResolvedPackage.decEq

deriving instance DecidableEq for Error
deriving instance DecidableEq for Count
deriving instance DecidableEq for Constructed
deriving instance DecidableEq for Reduction
deriving instance DecidableEq for Goal
deriving instance DecidableEq for Quod.Datum.Instance

end

end Quod.Datum
