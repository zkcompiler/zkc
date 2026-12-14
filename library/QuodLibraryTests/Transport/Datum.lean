module

import QuodLibrary.Transport.Datum
import Quod.Datum.Check.Code

/-! The declarations of the transport unit, its package and its wrapper pass the checks of a
vocabulary and of code, at several widths and capacities of the seed, a capacity of zero
among them; and what the checks refuse. No code of the package or the wrapper asks for a
stop. -/

namespace QuodLibraryTests.Transport.Datum

open Quod.Datum QuodLibrary.Transport

/-! ## The vocabulary -/

example : (vocabulary 1 1).check = .ok () := by decide +kernel
example : (vocabulary 2 3).check = .ok () := by decide +kernel
example : (vocabulary 1 0).check = .ok () := by decide +kernel

-- The hash is a function of the two numbers: two shapes of a seed are two operations.
example : hash 1 1 ≠ hash 1 2 := by decide
example : (port 1 1).operation = (hash 1 1).key := rfl

-- Refused: the functions out of the order of their keys.
example : (⟨[], [slot, same, concat, chunked], [hash 1 1], []⟩ : Vocabulary).check =
    .error (.order "functions") := by
  decide +kernel

/-! ## The package and the wrapper -/

example : (linePackage 1 1).check = .ok () := by decide +kernel
example : (linePackage 4 2).check = .ok () := by decide +kernel
example : (linePackage 1 0).check = .ok () := by decide +kernel

example : (lineVerifier ⟨#[7]⟩ 0 1 1).check = .ok () := by decide +kernel
example : (lineVerifier ⟨#[]⟩ 3 4 2).check = .ok () := by decide +kernel
example : (lineVerifier ⟨#[7]⟩ 0 1 0).check = .ok () := by decide +kernel

-- Refused: the body of a coin as the body of `receive`, which reads a coin of a type that is
-- only data; and a package that does not use the hash that it asks.
example : ({ linePackage 1 1 with
    operations := [(Core.receive.key, coinBody 1 1), (Core.coin.key, coinBody 1 1)] } :
      Package).check = .error (.type "static family") := by
  decide +kernel
example : ({ linePackage 1 1 with uses := ⟨[], []⟩ } : Package).check =
    .error (.role "operation") := by
  decide +kernel

-- Refused: a hearing program that may also say something.
example : ({ lineVerifier ⟨#[7]⟩ 0 1 1 with
    slots := [⟨0, [claim], transcript, [Core.coin.key, Core.receive.key, Core.send.key]⟩,
      decisionSlot, naturalsSlot] } : Def).check = .error (.role "interface") := by
  decide +kernel

-- The code of the frames of the naturals, at no natural and at three.
example : (naturalsCode 0 1 1 0).check = .ok () := by decide +kernel
example : (naturalsCode 0 1 1 3).check = .ok () := by decide +kernel
-- Refused: the code of the frames of three naturals written as if it had two.
example : ({ naturalsCode 0 1 1 3 with signature := ⟨2, [], .bytes, ⟨[], []⟩⟩ } : Def).check ≠
    .ok () := by
  decide +kernel

/-! ## The entry -/

/-- A hearing program of the claim, a Boolean, that hears one Boolean and gives it. -/
def hearsOne (interface : List OperationKey) : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool], .bool, interface⟩
  body := .mk [.op .bool Core.receive.key ⟨[], [.bool]⟩ []] 0

/-- A decision of the claim and the Boolean that accepts. -/
def accepts : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, .bool], Core.unit, ⟨[], []⟩⟩
  body := .mk [.compute Core.unit (.tuple [])] 0

def entryOf (interface : List OperationKey) : Resolved :=
  lineInstance ⟨#[7]⟩ 0 1 1 (.mk (hearsOne interface) 0 [] [] [] []) (.mk accepts 0 [] [] [] []) 0
    [.bool, .bool, Core.unit] []

example : (entryOf [Core.coin.key, Core.receive.key]).checked (vocabulary 1 1) = true := by
  decide +kernel
example : (entryOf [Core.receive.key]).checked (vocabulary 1 1) = true := by decide +kernel
-- At two naturals of the instance: each filler is at them, the code of the frames of the
-- naturals too.
example : (lineInstance ⟨#[7]⟩ 0 1 1
    (.mk { hearsOne [Core.receive.key] with signature := ⟨2, [.bool], .bool, [Core.receive.key]⟩ }
      0 [] [] [] [])
    (.mk { accepts with signature := ⟨2, [.bool, .bool], Core.unit, ⟨[], []⟩⟩ } 0 [] [] [] []) 2
    [.bool, .bool, Core.unit] []).checked (vocabulary 1 1) = true := by
  decide +kernel
-- Refused: a hearing program that may also say something fills no slot of the wrapper.
example : (entryOf [Core.receive.key, Core.send.key]).checked (vocabulary 1 1) = false := by
  decide +kernel
-- Refused: a claim that is no type of data.
example : (lineInstance ⟨#[7]⟩ 0 1 1 (.mk (hearsOne [Core.receive.key]) 0 [] [] [] [])
    (.mk accepts 0 [] [] [] []) 0 [.handle key% "word" [] [], .bool, Core.unit] []).checked
      (vocabulary 1 1) = false := by
  decide +kernel

/-! ## Only rejections -/

mutual

/-- Whether a statement asks for a stop, in any body that it holds. -/
def statementStops : Statement → Bool
  | .exit .stop => true
  | .branch _ _ _ arms => armsStop arms
  | .loop _ _ _ _ _ _ body | .search _ _ _ _ _ _ body | .run _ body _ _ _ _ => bodyStops body
  | _ => false

/-- Whether a body asks for a stop. -/
def bodyStops : Body → Bool
  | .mk statements _ => statementsStop statements

def statementsStop : List Statement → Bool
  | [] => false
  | statement :: rest => statementStops statement || statementsStop rest

def armsStop : List Body → Bool
  | [] => false
  | body :: rest => bodyStops body || armsStop rest

end

example : (linePackage 1 1).operations.all (!bodyStops ·.2) = true := by decide
example : bodyStops (lineVerifier ⟨#[7]⟩ 0 1 1).body = false := by decide
-- The scan sees a stop where there is one.
example : bodyStops (.mk [.branch Core.unit .boolean 0 [ending .reject Core.unit,
    ending .stop Core.unit]] 0) = true := by
  decide

end QuodLibraryTests.Transport.Datum
