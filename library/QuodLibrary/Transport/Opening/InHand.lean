module

public import QuodLibrary.Transport.Opening.Sender
public import Demonstrandum.Semantics.Calls

/-!
# The two wrappers in hand are the wrappers under their laws' environments

The verifier in hand and the sender in hand (`verifierInHand`, `senderInHand`) are the wrappers
with their slots and packages filled. This module says what they mean, so that the two laws of
the wrappers (`verifierDef_process`, `senderDef_process`) are laws of the code in hand.

**The packages in hand** (`checkingInHand_meaning`, `committingInHand_meaning`): the package that
checks, in hand, means the package of code over the checks of the uses, and the package that
commits the package of code over the commitments and presentations that a prover runs of them, as
the laws install them.

**The equations** (`verifierInHand_meaning`, `senderInHand_meaning`): at its own naturals, the
meaning of a wrapper in hand is the language's `eval` of the wrapper in exactly the environment
of its law. A filler in hand is given its leading naturals and then those of the call, where
the law's slot is given the naturals of the instance whatever the call gives; the two agree,
since each wrapper calls each slot with as many naturals and values as the slot declares
(`verifierDef_calls`, `senderDef_calls`), and a definition reads its slots only as it calls them
(`Demonstrandum.eval_agreeAt`).

**Under the laws** (`verifierInHand_process`, `senderInHand_process`): rewritten by its equation,
the meaning of each wrapper in hand is the theory's side of the wrapper, by its law.

SKELETON: real.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum QuodLibrary.Commitment

/-! ## The meaning of the packages in hand -/

public section

variable {v : Vocabulary} (I : Interpretation v)

/-- **The package that checks, in hand, is the package of code over the checks.** -/
theorem checkingInHand_meaning (vocabulary : Vocabulary) (uses : List Use) :
    packageMeaning I (checkingInHand vocabulary uses) =
      evalPackage I ⟨[], uses.map fun use => meaning I use.code.check, []⟩
        (checkingPackage vocabulary uses) := by
  funext given values
  have unled := meanings_unled I [] (uses.map (·.code.check))
  rw [List.map_map, List.map_map] at unled
  rw [checkingInHand, packageMeaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, List.map_nil,
    packageMeanings_nil]
  exact congrArg (fun slots => evalPackage I ⟨[], slots, []⟩ _ given values) unled

/-- **The package that commits, in hand, is the package of code over the commitments and the
presentations.** -/
theorem committingInHand_meaning (vocabulary : Vocabulary) (uses : List CommittingUse) :
    packageMeaning I (committingInHand vocabulary uses) =
      evalPackage I ⟨[], uses.flatMap fun use =>
        [meaning I use.committing.commit, meaning I use.committing.present], []⟩
        (committingPackage vocabulary uses) := by
  funext given values
  have unled := meanings_unled I []
    (uses.flatMap fun use => [use.committing.commit, use.committing.present])
  simp only [List.map_flatMap, List.map_cons, List.map_nil] at unled
  rw [committingInHand, packageMeaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, List.map_nil,
    packageMeanings_nil]
  exact congrArg (fun slots => evalPackage I ⟨[], slots, []⟩ _ given values) unled

end

end QuodLibrary.Transport

/-! ## The meaning of the wrappers in hand -/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum QuodLibrary.Commitment

public section

variable {v : Vocabulary} (I : Interpretation v)

/-- The own naturals of an instance, at those naturals, are the naturals. -/
theorem sized_ownNaturals (naturals : List Nat) :
    (ownNaturals naturals.length).mapM (sized naturals []) = .ok naturals :=
  sized_parameters naturals

/-- The wrapper of the verifier calls each slot as the slot declares. -/
theorem verifierDef_calls (vocabulary : Vocabulary) (kinds : List KindDecl) (setups : Ty)
    (keeper : PackageSignature) (root : ByteArray) (profile width capacity : Nat) :
    Body.callsAsDeclared
        (verifierDef vocabulary kinds setups keeper root profile width capacity).slots
        (verifierDef vocabulary kinds setups keeper root profile width capacity).body =
      true := by
  rfl

/-- The wrapper of the sender calls each slot as the slot declares. -/
theorem senderDef_calls (vocabulary : Vocabulary) (kinds : List KindDecl) (setups : Ty)
    (local_ : List OperationKey) (keeper : PackageSignature) (root : ByteArray)
    (profile width capacity : Nat) :
    Body.callsAsDeclared
        (senderDef vocabulary kinds setups local_ keeper root profile width capacity).slots
        (senderDef vocabulary kinds setups local_ keeper root profile width capacity).body =
      true := by
  rfl

/-- **The verifier in hand is the verifier's wrapper under its law's environment.** At its own
naturals, the meaning of the verifier in hand is the language's `eval` of the verifier's wrapper
with the hearer, the decision, the code of the naturals and the reader at those naturals in its
slots, and the line's package and the package of code over the checks of the uses installed: the
left side of `verifierDef_process`. -/
theorem verifierInHand_meaning (vocabulary : Vocabulary) (uses : List Use) (root : ByteArray)
    (profile width capacity : Nat) (hearer decision reader : Resolved) (naturals : List Nat)
    (families : List Ty) (values : List (Val I.carrier)) :
    meaning I (verifierInHand vocabulary uses root profile width capacity hearer decision reader
        naturals.length families) naturals values =
      eval I
        ⟨families.map (Ty.family naturals [] []),
          [fun _ values => meaning I hearer naturals values,
            fun _ values => meaning I decision naturals values,
            fun _ _ => meaning I (.mk (naturalsCode profile width capacity
              naturals.length) 0 [] [] [] []) naturals [],
            fun _ values => meaning I reader naturals values],
          [packageMeaning I (.mk (linePackage width capacity) 0 [] [] [] []),
            evalPackage I ⟨[], uses.map fun use => meaning I use.code.check, []⟩
              (checkingPackage vocabulary uses)]⟩
        (verifierDef vocabulary (uses.map (·.kind)) (setupsType uses)
          (checkingPackage vocabulary uses).signature root profile width capacity)
        [] values := by
  rw [verifierInHand, meaning_mk]
  simp only [Nat.le_refl, ↓reduceIte, List.take_length, List.drop_length]
  refine congrFun (congrFun (eval_agreeAt (verifierDef_calls ..) ?_) []) values
  refine ⟨rfl, ?_, ?_⟩
  · show packageMeanings I naturals ([_, checkingInHand vocabulary uses].map (·, [])) = _
    rw [packageMeanings_unled, List.map_cons, List.map_cons, List.map_nil,
      checkingInHand_meaning]
  · intro position signature declared sizes values counted given
    obtain rfl : sizes = [] := List.eq_nil_of_length_eq_zero (by
      match position, declared with
      | 0, declared | 1, declared | 2, declared | 3, declared => cases declared; exact counted)
    match position, declared with
    | 0, declared | 1, declared | 3, declared =>
      cases declared
      simp only [meanings_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map,
        sized_ownNaturals, List.append_nil]
    | 2, declared =>
      cases declared
      obtain rfl : values = [] := List.eq_nil_of_length_eq_zero given
      simp only [meanings_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map,
        sized_ownNaturals, List.append_nil]

/-- **The sender in hand is the sender's wrapper under its law's environment.** At its own
naturals, the meaning of the sender in hand is the language's `eval` of the sender's wrapper with
the speaking group's program at those naturals and the roles, the decision, the code of the
naturals and the reader at those naturals in its slots, and the line's sender and the package of
code over the commitments and presentations of the uses installed: the left side of
`senderDef_process`. -/
theorem senderInHand_meaning (vocabulary : Vocabulary) (uses : List CommittingUse)
    (local_ : List OperationKey) (root : ByteArray) (profile width capacity : Nat)
    (speaker decision reader : Resolved) (naturals roles : List Nat) (families : List Ty)
    (values : List (Val I.carrier)) :
    meaning I (senderInHand vocabulary uses local_ root profile width capacity speaker decision
        reader naturals.length roles families) naturals values =
      eval I
        ⟨families.map (Ty.family naturals [] []),
          [fun _ values => meaning I speaker (naturals ++ roles) values,
            fun _ values => meaning I decision naturals values,
            fun _ _ => meaning I (.mk (naturalsCode profile width capacity
              naturals.length) 0 [] [] [] []) naturals [],
            fun _ values => meaning I reader naturals values],
          [packageMeaning I (.mk (senderPackage width capacity) 0 [] [] [] []),
            evalPackage I ⟨[], uses.flatMap fun use =>
              [meaning I use.committing.commit, meaning I use.committing.present], []⟩
              (committingPackage vocabulary uses)]⟩
        (senderDef vocabulary ((checkedUses uses).map (·.kind)) (setupsType (checkedUses uses))
          local_ (committingPackage vocabulary uses).signature root profile width capacity)
        [] values := by
  rw [senderInHand, meaning_mk]
  simp only [Nat.le_refl, ↓reduceIte, List.take_length, List.drop_length]
  refine congrFun (congrFun (eval_agreeAt (senderDef_calls ..) ?_) []) values
  refine ⟨rfl, ?_, ?_⟩
  · show packageMeanings I naturals ([_, committingInHand vocabulary uses].map (·, [])) = _
    rw [packageMeanings_unled, List.map_cons, List.map_cons, List.map_nil,
      committingInHand_meaning]
  · intro position signature declared sizes values counted given
    obtain rfl : sizes = [] := List.eq_nil_of_length_eq_zero (by
      match position, declared with
      | 0, declared | 1, declared | 2, declared | 3, declared => cases declared; exact counted)
    match position, declared with
    | 0, declared =>
      cases declared
      simp only [meanings_cons, List.getElem?_cons_zero, Option.map, sized_ownNaturals,
        List.append_nil, List.mapM_append, sized_literals]
      rfl
    | 1, declared | 3, declared =>
      cases declared
      simp only [meanings_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map,
        sized_ownNaturals, List.append_nil]
    | 2, declared =>
      cases declared
      obtain rfl : values = [] := List.eq_nil_of_length_eq_zero given
      simp only [meanings_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map,
        sized_ownNaturals, List.append_nil]

end

end QuodLibrary.Transport

/-! ## The wrappers in hand under the laws -/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary.Commitment QuodLibrary.Commitment.Keeper

public section

variable {v : Vocabulary} (I : Interpretation v)

/-- **The verifier in hand is the theory's side of the verifier's wrapper.** Under the premises of
`verifierDef_process`, its families read at the naturals, the meaning of the verifier in hand at
the naturals is the stage under the handler that checks, read by the line's reader from the proof
(`verifierProcess`). -/
theorem verifierInHand_process {width capacity : Nat}
    (install : LineInstallation I width capacity)
    (vocabulary : Vocabulary) (holds : v.holds vocabulary = true) (uses : List Use)
    (test : Occurrence I (groundsOf uses) → Process I Bool)
    (serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true)
    (setups : SetupsOf I uses)
    (shares : ∀ entry ∈ withSetups I setups, CheckShare I (groundsOf uses) test entry.1 entry.2)
    (root : ByteArray) (profile : Nat) (hearer decision : Resolved) (naturals : List Nat)
    (families : List Ty) (claim : GroundTy)
    (typed : (families.map (Ty.family naturals [] [])).head? = some fun _ => claim)
    (hears : ∀ stated, Effects.Only ([Core.coin.key, Core.receive.key] ++
      uses.map (.ofKind ·.kind.key .receive)) (meaning I hearer naturals [stated]))
    (asks : ∀ stated view, Effects.Only (uses.map (.ofKind ·.kind.key .query))
      (meaning I decision naturals [stated, view]))
    (given : ElAll I.carrier [.bytes, claim, .bytes]) (reader : Resolved)
    (carried : meaning I reader naturals [encode I.carrier claim given.2.1] =
      pure (setupsValue I setups)) :
    let lineOf := lineInput I profile naturals claim given.1 given.2.1
    meaning I (verifierInHand vocabulary uses root profile width capacity hearer decision reader
        naturals.length families) naturals (encodeAll I.carrier _ given) =
      verifierProcess I profile (lineDraw I width capacity)
        (lineCell I install.admitted root.data.toList lineOf) (groundsOf uses)
        test (meaning I hearer naturals [encode I.carrier claim given.2.1])
        (fun view => meaning I decision naturals [encode I.carrier claim given.2.1, view])
        given.2.2.1.data.toList := by
  rw [verifierInHand_meaning]
  exact verifierDef_process I install vocabulary holds uses test serves setups shares
    root profile hearer decision naturals _ claim typed hears asks given reader carried

/-- **The sender in hand is the line's sender at the speaking group under the handler that
commits.** Under the premises of `senderDef_process`, its families read at the naturals, the
meaning of the sender in hand at the uses, each with what the prover runs of it (`runs`), at the
naturals is the line's sender (`senderProcess`) at the speaking group's program and the decision at
its view under the handler that commits. -/
theorem senderInHand_process {width capacity : Nat}
    (install : LineInstallation I width capacity)
    (vocabulary : Vocabulary) (holds : v.holds vocabulary = true) (uses : List Use)
    (runs : Use → CommittingCode) (programs : Programs I (groundsOf uses) (keptOf uses runs))
    (serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true)
    (setups : SetupsOf I uses)
    (shares : ∀ entry ∈ withSetups I setups,
      CommitShare I (groundsOf uses) programs ⟨entry.1, runs entry.1⟩ entry.2)
    (root : ByteArray) (profile : Nat) (speaker decision : Resolved) (naturals roles : List Nat)
    (families : List Ty) (claim witness : GroundTy)
    (typed : (families.map (Ty.family naturals [] [])).take 2 =
      [fun _ => claim, fun _ => witness])
    (five : (families.map (Ty.family naturals [] [])).length = 5)
    (own : List OperationKey) (local_ : own.all Apart = true)
    (speaks : ∀ stated known, Effects.Only ([Core.send.key, Core.getCoin.key] ++
      uses.map (.ofKind ·.kind.key .send) ++ own) (meaning I speaker (naturals ++ roles)
        [stated, known]))
    (triple : ∀ (stated : El I.carrier claim) (known : El I.carrier witness), Safe I (fun _ => True)
      (fun value => ∃ items, value = Val.tuple items ∧ items.length = 3)
      (meaning I speaker (naturals ++ roles)
        [encode I.carrier claim stated, encode I.carrier witness known]))
    (asks : ∀ stated view, Effects.Only (uses.map (.ofKind ·.kind.key .query))
      (meaning I decision naturals [stated, view]))
    (given : ElAll I.carrier [.bytes, claim, witness]) (reader : Resolved)
    (carried : meaning I reader naturals [encode I.carrier claim given.2.1] =
      pure (setupsValue I setups)) :
    let lineOf := lineInput I profile naturals claim given.1 given.2.1
    let stated := encode I.carrier claim given.2.1
    meaning I (senderInHand vocabulary (committingUses runs uses) own root profile width capacity
        speaker decision reader naturals.length roles families) naturals
        (encodeAll I.carrier _ given) =
      senderProcess I profile install.admitted root.data.toList lineOf
        ((·.1) <$> (simulateQ (committing I (groundsOf uses) programs)
          (meaning I speaker (naturals ++ roles) [stated, encode I.carrier witness given.2.2.1] >>=
            fun result => meaning I decision naturals
              [stated, givenView I result])).run []) := by
  rw [senderInHand_meaning, checkedUses_committingUses]
  simp only [committingUses, List.flatMap_map]
  exact senderDef_process I install vocabulary holds uses runs programs serves setups shares
    root profile speaker decision naturals roles _ claim witness typed
    five own local_ speaks triple asks given reader carried

end

end QuodLibrary.Transport
