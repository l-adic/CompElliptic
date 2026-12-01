/-
Copyright (c) 2026 CompElliptic Contributors. All rights reserved.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Gregor Mitscha-Baude
-/
import MsmTest.Sample

/-!
# The Montgomery MSMs agree with the naive sum, compiled

`MsmMont.msmMont_eq_msm` and `MsmMontPallas.msmMont_eq_msm` say that the kernel value of the MSM is
the naive sum. This executable compares the two as they are compiled, which no theorem speaks of:
on random terms, and on the cases at the edges of the conversions. It exits with 1 if one of them
disagrees.

Run it with `lake exe msm-check [seed]`. It is an executable rather than a `#guard`, so that
it runs compiled: the interpreter is slow on the limbs.
-/

namespace MsmTest

open CompElliptic.CurveForms.ShortWeierstrass

/-- The naive sum, through the group law of the affine points. -/
def naive (C : Curve) (ts : List (Nat × SWPoint C.E)) : SWPoint C.E :=
  (ts.map fun t => t.1 • t.2).sum

/-- The cases: a name, a window and the terms. -/
def cases (C : Curve) : StateM UInt64 (List (String × Nat × List (Nat × SWPoint C.E))) := do
  let mut out := #[]
  -- random terms, over a range of sizes and windows
  for (n, c) in [(1, 1), (2, 3), (3, 4), (5, 5), (8, 7), (8, 8), (13, 10), (20, 12), (33, 8)] do
    out := out.push (s!"random, n = {n}", c, ← terms C n)
  -- windows at and beyond the 256 bits that the kernel covers
  let ts ← terms C 4
  for c in [2, 6, 9, 11, 13, 15, 16] do
    out := out.push ("random, n = 4", c, ts)
  -- the identity, on its own and among other points
  let p := C.smul (← randBelow C.order) C.gen
  let q := C.smul (← randBelow C.order) C.gen
  let k ← randBelow C.order
  out := out.push ("no terms", 8, [])
  -- a window whose buckets no kernel could allocate, so that this has to return without running it
  out := out.push ("no terms, window 64", 64, [])
  out := out.push ("one identity", 8, [(k, 0)])
  out := out.push ("identities among points", 8, [(k, 0), (k, p), (0, q), (1, 0), (k + 1, q)])
  -- sums that meet the exceptional cases of an incomplete addition
  out := out.push ("equal points, equal scalars", 8, [(k, p), (k, p), (k, p)])
  out := out.push ("a point and its negation", 8, [(k, p), (k, -p)])
  out := out.push ("a point and its negation, and another", 8, [(k, p), (k, -p), (7, q)])
  -- scalars at the edges: small, at the order, at and beyond the 256 bits of the kernel
  let edges := [0, 1, 2, 2 ^ 8 - 1, 2 ^ 8, C.order - 1, C.order, C.order + 1, 2 ^ 255 - 1, 2 ^ 255,
    2 ^ 256 - 1, 2 ^ 256, 2 ^ 256 + 1, 2 ^ 300 + 12345]
  for e in edges do
    out := out.push (s!"scalar {e}", 8, [(e, p)])
  out := out.push ("all edge scalars", 8, edges.map fun e => (e, q))
  return out.toList

/-- Compare on every case; the number of disagreements. -/
def check (C : Curve) (seed : UInt64) : IO Nat := do
  let cs := (cases C).run' seed |>.run
  let mut bad := 0
  for (name, c, ts) in cs do
    unless C.mont c ts = naive C ts do
      bad := bad + 1
      IO.eprintln s!"{C.name}: disagreement: {name}, window {c}"
  IO.println s!"{C.name}: {cs.length} cases, {bad} disagreements"
  return bad

/-- Check both curves; the executable is `MsmExe/Check.lean`. -/
def checkMain (args : List String) : IO UInt32 := do
  let seed := (args.head?.bind (·.toNat?)).getD 1
  let bad := (← check vesta seed.toUInt64) + (← check pallas seed.toUInt64)
  return if bad = 0 then 0 else 1

end MsmTest
