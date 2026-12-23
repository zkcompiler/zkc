module

public import QuodLibraryTests.Transport.Opening.SourceStage
public import Demonstrandum.Source.Opening
public import DemonstrandumTests.Support.KernelRfl

/-! The checked source of the stage `linked` as an export (`source`), and its interaction at names
at the reader of heard values (`interaction`). By the tallies of the description, at every claim
the hearing hears at most one value (`heard`) and has at most one block (`blocks`); by the cost of
the decision, at any tariff the interaction is bounded at the count 2 and the work of twice the
tariff at the label served (`bounded`). -/

@[expose] public section

namespace QuodSchemesTests.SourceStage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt)
open QuodLibraryTests.Transport.Opening.Refused (served)
open QuodLibraryTests.Commitment.Premises (J reprice)
open QuodLibraryTests.Commitment.Premises.SourceStage
open Demonstrandum.Source (Exported heardTally_tells blockTally_tells)

/-- The linked description of the stage as an export at the vocabulary of the stage. -/
def source : Exported (jointAt 3) := ⟨linked, by decide +kernel⟩
/-- The interaction at names of `source` at the reader of heard values, at no naturals. -/
abbrev interaction := source.names J reader []

/-- At every claim the hearing of `interaction` hears at most one value. -/
theorem heard (s : V) : (interaction.hearing s).heardAtMost 1 :=
  (Source.names_tells (heardTally_tells reader 1) source checked [] s 0 1 (by kernel_rfl)
    ⟨le_rfl, trivial⟩ (fun _ => ⟨le_rfl, trivial⟩)).2

/-- At every claim the hearing of `interaction` has at most one block. -/
theorem blocks (s : V) : (interaction.hearing s).blocksAtMost 1 :=
  (Source.names_tells (blockTally_tells reader 1) source checked [] s
    (0, false) (0, true) (by kernel_rfl) ⟨le_rfl, by simp [Hearing.blocksInside]⟩
    (fun _ => ⟨le_rfl, by simp [Hearing.blocksInside]⟩)).2

/-- **The interaction of the source is bounded at two queries**: at any tariff, it is bounded at
the count 2 and the work of twice the tariff at the label served. -/
theorem bounded (tariff : OracleLabel → Nat) :
    Opening.Bounded interaction tariff 2 (2 * tariff served) := by
  let price : Performing := fun _ _ => Cost.one (.operation query)
  have pays : Charges J (fun _ => 1) price (.operation query) (.operation query) :=
    fun _ _ _ => ⟨le_rfl,le_rfl⟩
  have cost : costIn decision price [] (.operation query) = 2 := by kernel_rfl
  have fits := Source.bounded_of_cost reader source [] projected pays cost.le cost.le
  exact fun s t => reprice tariff (fits s t)

end QuodSchemesTests.SourceStage

end
