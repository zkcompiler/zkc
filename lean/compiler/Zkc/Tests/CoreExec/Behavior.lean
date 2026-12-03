import Zkc.Tests.CoreExec.LineHelpers

/-!
Native finite-model behavioral and regression suite for:
- Canonical wire formats (`Zkc.Core.Format.Canonical`).
- The identities of schemes (`schemeIdentity`) and the labels of sites.
- Controls of the Schnorr scheme under its lines that the rows of `Lines` do not make one by
  one: each changed proof refused, the proof of another witness refused, and proofs at two
  statements with one commitment refused at each other's statement.
- The two roles of the protocol against each other with no line (`runInteractive`).
- Distribution-aware `V.LawKey` dispatch in `SuiteSlot.decode` (`ModuleRef.lawMembers`).
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

/-- The proof of the Schnorr fixtures' prover under its lines, with the nonce `5`. -/
private def proofOf (L : Lines deployVocab) (witness statement : Nat) : Option (List Nat) :=
  linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L witness statement

/-- Whether the Schnorr fixtures' verifier under its lines accepts. -/
private def accepts (L : Lines deployVocab) (statement : Nat) (proof : List Nat) : Bool :=
  linedVerify deployModel 512 schnorrInputs (fixedNonceSource 0) L statement proof

private def rejects (L : Lines deployVocab) (statement : Nat) (proof : List Nat) : Bool :=
  linedRejects deployModel 512 schnorrInputs (fixedNonceSource 0) L statement proof

/-- The canonical natural below a bound, with the composition's refusals. -/
private def below (bound : Nat) : Format CanonicalRefusal Nat Nat :=
  Format.bounded (canonicalNatural bound) bound .unfit .unread

/-- The canonical Boolean. -/
private def boolean : Format CanonicalRefusal Nat Bool := Format.bool (below 2) .unread

def runBehaviorSuite (env : SuiteEnv) : Nat × Array String := runChecks do
  -- Canonical wire format checks
  expect "byteWidth_cases" <|
    byteWidth 0 == 0 &&
    byteWidth 1 == 0 &&
    byteWidth 2 == 1 &&
    byteWidth 256 == 1 &&
    byteWidth 257 == 2 &&
    byteWidth (2 ^ 64) == 8 &&
    byteWidth (2 ^ 65) == 9

  expect "natural_below_a_bound_roundtrip_and_refusals" <|
    ((below 257).write 256).toOption == some [0, 1] &&
    ((below 257).read [0, 1, 99]).toOption == some (256, [99]) &&
    ((below 257).read [1, 1]).toOption == none &&
    ((below 257).read [256, 0]).toOption == none &&
    ((below 17).write 16).toOption == some [16] &&
    ((below 17).read [17]).toOption == none &&
    ((below 17).read []).toOption == none &&
    ((below 256).write 255).toOption == some [255] &&
    ((below 1).write 0).toOption == some [] &&
    (match (below 257).write 300 with | .error .unfit => true | _ => false) &&
    (match (below 257).read [1, 1] with | .error .unread => true | _ => false)

  expect "boolean_roundtrip_and_refusals" <|
    (boolean.write false).toOption == some [0] &&
    (boolean.write true).toOption == some [1] &&
    (boolean.read [0, 42]).toOption == some (false, [42]) &&
    (boolean.read [1]).toOption == some (true, []) &&
    (boolean.read [2]).toOption == none &&
    (boolean.read []).toOption == none

  expect "leb128_roundtrip_and_shortest_form" <|
    writeNat 0 == [0] &&
    writeNat 127 == [127] &&
    writeNat 128 == [128, 1] &&
    writeNat 300 == [172, 2] &&
    readNat [0, 7] == some (0, [7]) &&
    readNat [128, 1, 9] == some (128, [9]) &&
    readNat [172, 2] == some (300, []) &&
    readNat [128, 0] == none &&
    readNat [129, 0] == none &&
    readNat [128, 128, 0] == none &&
    readNat [256] == none

  expect "collections_roundtrip_and_refusals" <|
    ((Format.many (below 17) 3).write [1, 5, 16]).toOption == some [1, 5, 16] &&
    ((Format.many (below 17) 3).read [1, 5, 16, 99]).toOption == some ([1, 5, 16], [99]) &&
    ((Format.many (below 17) 3).read [1, 5]).toOption == none &&
    ((Format.many (below 17) 3).read [1, 5, 17]).toOption == none &&
    ((Format.many (below 17) 0).write []).toOption == some [] &&
    ((Format.counted (below Format.naturalBound) boolean).write [true, false, true]).toOption ==
      some [3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] &&
    ((Format.counted (below Format.naturalBound) boolean).read
        [3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 88]).toOption == some ([true, false, true], [88]) &&
    ((Format.counted (below Format.naturalBound) boolean).read
        [3, 0, 0, 0, 0, 0, 0, 0, 1, 0]).toOption == none &&
    ((Format.counted (below Format.naturalBound) boolean).read [3, 1, 0, 1]).toOption == none

  -- The canonical format of a type is the composition over the canonical leaves
  expect "canonical_format_of_types" <|
    ((canonicalFormat deployModel deployCodecs .nat).write 300).toOption ==
      some [44, 1, 0, 0, 0, 0, 0, 0] &&
    (match (canonicalFormat deployModel deployCodecs .nat).write (2 ^ 64) with
      | .error .unfit => true | _ => false) &&
    ((canonicalFormat deployModel deployCodecs (.fin 256)).write 7).toOption == some [7] &&
    ((canonicalFormat deployModel deployCodecs (.seq (.fin 256) (some 3))).write
        [1, 2, 3]).toOption == some [1, 2, 3] &&
    ((canonicalFormat deployModel deployCodecs (.tuple (.cons dScalar (.cons dPoint .nil)))).write
        ((7 : Nat), ((13 : Nat), ()))).toOption == some [7, 13] &&
    ((canonicalFormat deployModel deployCodecs (.tuple (.cons dScalar (.cons dPoint .nil)))).read
        [7, 13, 99]).toOption.map (·.2) == some [99] &&
    ((canonicalFormat deployModel deployCodecs dScalar).read [11]).toOption.isNone

  -- The identity of a scheme binds its declaration
  expect "scheme_identities_distinct" <|
    ([schnorrDecl, schnorrTaggedDecl, schnorrTaggedOtherAppDecl, schnorrAppCtxDecl,
        schnorrCompactDecl].map (schemeIdentity deployEncoder env.admittedSuite)).Nodup

  -- The Schnorr scheme under its lines: each change refused, and the statement bound
  match env.linesOf schnorrDecl with
  | some L =>
      expect "schnorr_honest" <|
        match proofOf L 7 13 with
        | some proof =>
            proof.length == 2 &&
            proof.all (fun b => decide (b < 256)) &&
            accepts L 13 proof
        | none => false

      expect "schnorr_negative_controls" <|
        match proofOf L 7 13, proofOf L 6 13 with
        | some proof, some ofAnotherWitness =>
            rejects L 12 proof &&
            rejects L 13 [proof.getD 0 0, (proof.getD 1 0 + 1) % 11] &&
            rejects L 13 (proof.take 1) &&
            rejects L 13 (proof ++ [0]) &&
            rejects L 13 [proof.getD 0 0, 11] &&
            rejects L 13 ofAnotherWitness
        | _, _ => false

      -- A second witness and statement whose proof differs from the first: at the witness `1`
      -- and the statement `2` the two proofs coincide.
      expect "schnorr_statement_bound" <|
        match proofOf L 7 13, proofOf L 3 8 with
        | some p1, some p2 =>
            p1.getD 0 0 == p2.getD 0 0 &&
            p1 != p2 &&
            accepts L 13 p1 &&
            accepts L 8 p2 &&
            rejects L 13 p2 &&
            rejects L 8 p1
        | _, _ => false

      expect "schnorr_challenge_depends_on_the_statement" <|
        statementBound L 7 13 && statementBound L 3 8

      expect "schnorr_challenge_depends_on_the_commitment" <| commitmentBound L

      -- The two roles of the protocol against each other, with no line
      expect "schnorr_interactive_accepts" <|
        match schnorrInputs L.entry.ins 7 13 with
        | some ins =>
            let prover := roleMeaning deployModel L.admitted.program L.callee L.prover []
              (hideAll deployModel L.prover ins)
            let verifier := roleMeaning deployModel L.admitted.program L.callee L.verifier []
              (hideAll deployModel L.verifier ins)
            match runInteractive deployModel (fixedNonceSource 5) L.prover L.verifier prover
                verifier 32 with
            | (.ended (.returned _), .ended (.returned _), _) => true
            | _ => false
        | none => false
  | none =>
      expect "schnorr_resolves" false "schnorrDecl failed to resolve"

  expect "site_label_through_path_separation" <|
    msgLabel ⟨[⟨1⟩], ⟨5⟩⟩ != msgLabel ⟨[⟨2⟩], ⟨5⟩⟩ &&
    msgLabel ⟨[], ⟨5⟩⟩ != msgLabel ⟨[⟨1⟩], ⟨5⟩⟩ &&
    drawLabel ⟨[⟨1⟩], ⟨5⟩⟩ != drawLabel ⟨[⟨2⟩], ⟨5⟩⟩ &&
    msgLabel ⟨[⟨1⟩], ⟨5⟩⟩ != drawLabel ⟨[⟨1⟩], ⟨5⟩⟩

  -- Distribution-aware `V.LawKey` dispatch (`uniform` vs `nonzero` on `.fin 11`)
  expect "twoLaw_distribution_dispatch" <|
    let dUnif := (findSuiteLawDecoder twoLawEncoder env.admittedTwoLaw twoLawSuite [] tlByte
      .uniform tlElem).join.map (·.decode.hdr.key)
    let dNonZ := (findSuiteLawDecoder twoLawEncoder env.admittedTwoLaw twoLawSuite [] tlByte
      .nonzero tlElem).join.map (·.decode.hdr.key)
    let linesOf := fun declaration =>
      (Declaration.resolve twoLawEncoder env.admittedTwoLaw declaration).toOption.join
    match linesOf twoLawDecl, linesOf twoLawSwappedDecl with
    | some L, some swapped =>
        let prove := fun (L : Lines twoLawVocab) =>
          linedProve twoLawModel 128 twoLawInputs (fun _ _ => none) L 4 4
        let verify := fun (L : Lines twoLawVocab) (statement : Nat) (proof : List Nat) =>
          linedVerify twoLawModel 128 twoLawInputs (fun _ _ => none) L statement proof
        match prove L, prove swapped with
        | some p, some pSwapped =>
            dUnif == some ⟨104⟩ &&
            dNonZ == some ⟨105⟩ &&
            schemeIdentity twoLawEncoder env.admittedTwoLaw twoLawDecl !=
              schemeIdentity twoLawEncoder env.admittedTwoLaw twoLawSwappedDecl &&
            p != pSwapped &&
            verify L 4 p &&
            !verify L 5 p &&
            !verify L 4 pSwapped &&
            verify swapped 4 pSwapped
        | _, _ => false
    | _, _ => false

end Zkc.Core.Tests.CoreExec
