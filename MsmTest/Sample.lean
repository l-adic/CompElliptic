/-
Copyright (c) 2026 CompElliptic Contributors. All rights reserved.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Gregor Mitscha-Baude
-/
import CompElliptic.Curves.Pasta.Fast.MsmMont
import CompElliptic.Curves.Pasta.Fast.MsmMontPallas
import CompElliptic.Curves.Pasta.Fast.MsmProjPallas

/-!
# Sample inputs and the two curves, for the MSM executables

A seeded generator, so that a run can be repeated, and what the executables need of each curve.
-/

namespace MsmTest

open CompElliptic.CurveForms.ShortWeierstrass
open CompElliptic.Curves.Pasta
open CompElliptic.Curves.Pasta.Fast
open CompElliptic.Fields.Pasta

/-! ## Randomness -/

/-- One step of SplitMix64: the output and the next state. -/
def splitMix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), s)

/-- A natural number below `bound`, from 320 bits of the generator. -/
def randBelow (bound : Nat) : StateM UInt64 Nat := do
  let mut n := 0
  for _ in [0:5] do
    let w ← modifyGet splitMix
    n := n <<< 64 + w.toNat
  return n % bound

/-! ## The curves -/

/-- What the executables use of a curve: its affine group, and the multi-scalar multiplications. -/
structure Curve where
  /-- The name to print. -/
  name : String
  /-- The base field. -/
  F : Type
  [field : Field F]
  [decEq : DecidableEq F]
  /-- The curve. -/
  E : SWCurve F
  /-- The order of its group. -/
  order : Nat
  /-- A generator. -/
  gen : SWPoint E
  /-- A fast multiple of a point, to make sample points. -/
  smul : Nat → SWPoint E → SWPoint E
  /-- The projective Pippenger MSM over `ZMod`. -/
  zmod : Nat → List (Nat × SWPoint E) → SWPoint E
  /-- The same with its windows as parallel tasks. -/
  zmodPar : Nat → List (Nat × SWPoint E) → SWPoint E
  /-- The Pippenger MSM over Montgomery limbs. -/
  mont : Nat → List (Nat × SWPoint E) → SWPoint E

attribute [instance] Curve.field Curve.decEq

/-- Vesta. -/
def vesta : Curve where
  name := "Vesta"
  F := VestaBaseField
  E := Vesta.curve
  order := PALLAS_BASE_CARD
  gen := Vesta.Gpt
  smul := Projective.PVes.smulFast
  zmod := MsmProj.pippengerProjScatter
  zmodPar := MsmProj.pippengerProjScatterPar
  mont := MsmMont.msmMont

/-- Pallas. -/
def pallas : Curve where
  name := "Pallas"
  F := PallasBaseField
  E := Pallas.curve
  order := PALLAS_SCALAR_CARD
  gen := Pallas.Gpt
  smul := Projective.Pallas.smulFast
  zmod := MsmProjPallas.pippengerProjScatter
  zmodPar := MsmProjPallas.pippengerProjScatterPar
  mont := MsmMontPallas.msmMont

/-! ## Sample terms -/

/-- `n` points: a random start and steps of one random difference, so that one addition makes each
point. -/
def points (C : Curve) (n : Nat) : StateM UInt64 (List (SWPoint C.E)) := do
  let mut p := C.smul (← randBelow C.order) C.gen
  let d := C.smul (← randBelow C.order) C.gen
  let mut out := #[]
  for _ in [0:n] do
    out := out.push p
    p := p + d
  return out.toList

/-- `n` terms with scalars below the order of the group. -/
def terms (C : Curve) (n : Nat) : StateM UInt64 (List (Nat × SWPoint C.E)) := do
  let ps ← points C n
  ps.mapM fun p => do return (← randBelow C.order, p)

end MsmTest
