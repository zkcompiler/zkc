module

public import Demonstrandum.Bridge.Opening.Shares
public import Demonstrandum.Statement.Ownership
public import Quod.Datum.Binders
public import Quod.Datum.Equality

/-! Controls of the shares that the code gives (`Demonstrandum.Opening.checkShare_of_code`,
`commitShare_of_code`): the keys of the kinds are apart in both laws, and neither holds without
it. Two uses of one kind both serve it, are declared and are checked, and so is what a prover runs
of each. The check of the first gives `true` and that of the second `false`; the commit of the first
gives the commitment `true` and that of the second `false`. The use of a label of the kind is the
first, so the test and the programs that the code gives are those of the first, and the second has
neither share. One use alone has both. -/

namespace DemonstrandumTests.Bridge.Opening.Shares

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

@[expose] public section

/-- A kind of vectors of one natural. -/
def kind : KindDecl where
  key := key% "k"
  statics := ⟨0, []⟩
  payload := .sequence .nat (.literal 1)
  index := .bounded (.literal 1)
  answer := .nat
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal 1], [.nat]⟩

/-- The vocabulary of the kind. -/
def vocabulary : Vocabulary := ⟨[], [], [], [kind]⟩

/-- A library of no unit. -/
def library : Library vocabulary where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := []
  formats := ⟨fun _ _ _ => .empty, fun _ _ _ => none⟩
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

/-- The interpretation of the library. -/
abbrev J := library.interpretation

/-- A vocabulary with nothing: the code asks nothing. -/
def nothing : Vocabulary := ⟨[], [], [], []⟩

/-- The type of what a commit gives: a commitment that is a Boolean, and nothing kept. -/
def made : Ty := .tuple [.bool, Core.unit]

/-- A code of the kind whose check gives one Boolean. -/
def code (bit : Bool) : CommitmentCode where
  vocabulary := nothing
  setup := Core.unit
  com := .bool
  evidence := Core.unit
  check := Resolved.closed nothing 0 [Core.unit, .bool, kind.index, kind.answer, Core.unit] .bool
    ⟨[], []⟩ ((Binders.Code.compute (V := Nat) .bool (.boolean bit) .ret).body 5)

/-- What a prover runs beside such a code: its commit gives one Boolean as the commitment. -/
def committing (bit : Bool) : CommittingCode where
  kept := Core.unit
  commit := Resolved.closed nothing 0 [Core.unit, kind.payload] made ⟨[], []⟩
    ((Binders.Code.compute (V := Nat) Core.unit (.tuple []) fun unit =>
      .compute .bool (.boolean bit) fun com => .compute made (.tuple [com, unit]) .ret).body 2)
  present := Resolved.closed nothing 0 [Core.unit, kind.payload, Core.unit, kind.index] Core.unit
    ⟨[], []⟩ ((Binders.Code.compute (V := Nat) Core.unit (.tuple []) .ret).body 4)

/-- Two uses of the kind: the first gives `true`, the second `false`. -/
def uses : List Use := [⟨kind, code true⟩, ⟨kind, code false⟩]

/-- Their setups: neither has one. -/
def setups : SetupsOf J uses := ((), (), ())

/-- What a prover runs of a use: the commitment that it makes is what the check gives. -/
def runs (use : Use) : CommittingCode := committing (use.code.check = (code true).check)

example : uses.map (runs · |>.commit) = [(committing true).commit, (committing false).commit] := by
  decide +kernel

-- The keys are not apart. Every other premise of the two laws holds.
example : ¬ (uses.map (·.kind.key)).Nodup := by decide +kernel
example : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true := by decide +kernel
example : ∀ use ∈ uses, vocabulary.kind? use.kind.key = some use.kind := by decide +kernel
example : ∀ use ∈ uses, use.code.check.checked vocabulary false = true := by decide +kernel
example : ∀ use ∈ uses, (runs use).serves use.code vocabulary use.kind = true := by decide +kernel
example : ∀ use ∈ uses, (runs use).commit.checked vocabulary false = true ∧
    (runs use).present.checked vocabulary false = true := by decide +kernel

/-- A process run where every operation is refused: the code here asks none. -/
def run {α : Type} (process : Process J α) : Except Ending α :=
  OracleComp.construct (C := fun _ => Except Ending α) (fun value => .ok value)
    (fun node _ _ => match node with
      | .inl _ => .error .fault
      | .inr which => .error which) process

/-- The label of the kind. -/
def label : OracleLabel := ⟨key% "k", [], []⟩

/-- An occurrence at the label: a commitment, the position, the answer 3 and no evidence. -/
def occurrence (com : Bool) : Occurrence J (groundsOf uses) :=
  ⟨label, com, ⟨(⟨0, by decide +kernel⟩ : Fin 1), by decide +kernel⟩, (3 : Nat), ()⟩

/-- The Boolean that a run gives. -/
def outcome : Except Ending (Val J.carrier) → Option Bool
  | .ok (.bool bit) => some bit
  | _ => none

/-- The commitment that a run of a commit gives. -/
def committed : Except Ending (Val J.carrier) → Option Bool
  | .ok (.tuple [.bool bit, _]) => some bit
  | _ => none

-- The test that the code gives at the label is the check of the first use.
example : outcome (Val.bool <$> run (testOf J setups (occurrence true))) = some true := by
  decide +kernel

/-- **Control**: where two uses have one key, the second has no share of the check. -/
theorem check_apart : ¬ ∀ entry ∈ withSetups J setups,
    CheckShare J (groundsOf uses) (testOf J setups) entry.1 entry.2 := by
  intro all
  have same := all (⟨kind, code false⟩, .tuple []) (List.mem_cons_of_mem _ List.mem_cons_self)
    (occurrence true) (by decide +kernel)
  have ran := congrArg (fun process => outcome (run process)) same
  revert ran
  decide +kernel

/-- A payload at the label. -/
def payload : SentOf J (groundsOf uses) label := ⟨fun _ => (3 : Nat), by decide +kernel⟩

/-- **Control**: where two uses have one key, the second has no share of the commit. -/
theorem commit_apart : ¬ ∀ entry ∈ withSetups J setups,
    CommitShare J (groundsOf uses) (programsOf J setups runs) ⟨entry.1, runs entry.1⟩
      entry.2 := by
  intro all
  have same := (all (⟨kind, code false⟩, .tuple [])
    (List.mem_cons_of_mem _ List.mem_cons_self)).commit label payload (by decide +kernel)
  have ran := congrArg (fun process => committed (run process)) same
  revert ran
  decide +kernel

/-- One of the two alone has both shares. -/
example : ∀ entry ∈ withSetups J (uses := [⟨kind, code false⟩]) ((), ()),
    CheckShare J (groundsOf [⟨kind, code false⟩]) (testOf J (uses := [⟨kind, code false⟩]) ((), ()))
      entry.1 entry.2 :=
  checkShare_of_code (vocabulary := vocabulary) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

example : ∀ entry ∈ withSetups J (uses := [⟨kind, code false⟩]) ((), ()),
    CommitShare J (groundsOf [⟨kind, code false⟩])
      (programsOf J (uses := [⟨kind, code false⟩]) ((), ()) runs) ⟨entry.1, runs entry.1⟩
        entry.2 :=
  commitShare_of_code (vocabulary := vocabulary) _ _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end

end DemonstrandumTests.Bridge.Opening.Shares
