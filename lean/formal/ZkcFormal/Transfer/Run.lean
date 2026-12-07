module

public import ZkcFormal.Transfer.Statement

@[expose] public section

/-!
The game's run of a process, one step at a time, and its image under a rewriting of the
oracles: a rewriting that maps each step of one family of arms to the step of another maps the
run to the run.
-/


namespace ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess

variable {V : Vocabulary} {M : Model V} {Ins : Type} {Code : Type} [Fintype Code] [Nonempty Code]
  {dec : Decoding M Code} {T : KeyedTable M Ins dec} {ι : Type} {spec : OracleSpec ι}

omit [Fintype Code] [Nonempty Code] in
theorem runFrom_done (arms : Arms T spec) (ins : Ins) {A : Type} (a : A) (s : Feed M Code) :
    runFrom arms ins (.done a : Program M A) s = pure (some (.inl a, s)) := by
  simp [runFrom, embed]

omit [Fintype Code] [Nonempty Code] in
theorem runFrom_halt (arms : Arms T spec) (ins : Ins) {A : Type} (why : Stop) (s : Feed M Code) :
    runFrom arms ins (.halt why : Program M A) s = pure (some (.inr why, s)) := by
  simp [runFrom, embed]

omit [Fintype Code] [Nonempty Code] in
/-- The game's run of a process, one step. -/
theorem runFrom_call (arms : Arms T spec) (ins : Ins) {A : Type} (op : ROp M)
    (k : (RSig M).Reply op → Program M A) (s : Feed M Code) :
    runFrom arms ins (.call op k) s =
      step arms ins op s >>= fun o => o.elim (pure none) fun x => runFrom arms ins (k x.1) x.2 := by
  show ((answer arms ins op >>= fun r => simulateQ (answer arms ins) (embed (k r))).run s).run = _
  simp only [StateT.run_bind, OptionT.run_bind, Option.elimM]
  rfl

omit [Fintype Code] [Nonempty Code] in
/-- **A rewriting of the oracles that maps each step maps the run.** -/
theorem simulateQ_runFrom {ι' : Type} {spec' : OracleSpec ι'}
    (rewrite : QueryImpl spec (OracleComp spec')) (arms : Arms T spec) (arms' : Arms T spec')
    (ins : Ins)
    (steps : ∀ op s, simulateQ rewrite (step arms ins op s) = step arms' ins op s)
    {A : Type} (p : Program M A) (s : Feed M Code) :
    simulateQ rewrite (runFrom arms ins p s) = runFrom arms' ins p s := by
  induction p generalizing s with
  | done a => simp [runFrom_done]
  | halt why => simp [runFrom_halt]
  | call op k ih =>
    rw [runFrom_call, runFrom_call, simulateQ_bind, steps]
    refine bind_congr fun o => ?_
    cases o with
    | none => simp
    | some x => simpa using ih x.1 x.2

end ZkcFormal.Transfer
