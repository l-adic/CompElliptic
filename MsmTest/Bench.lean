/-
Copyright (c) 2026 CompElliptic Contributors. All rights reserved.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Gregor Mitscha-Baude
-/
import MsmTest.Sample

/-!
# Timings of the projective MSMs, compiled

The projective Pippenger MSM over `ZMod` (`pippengerProjScatter`, and `pippengerProjScatterPar` with
its windows as parallel tasks) against the one over Montgomery limbs (`msmMont`), on the same terms,
at a range of windows. The results are compared, so that each row is also a check.

Run it with `lake exe msm-bench [terms] [window …]`.
-/

namespace MsmTest

open CompElliptic.CurveForms.ShortWeierstrass

/-- A value and the milliseconds that it took. -/
def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let a ← IO.lazyPure f
  let t1 ← IO.monoMsNow
  return (a, t1 - t0)

/-- Time one curve; whether all results agree. -/
def bench (C : Curve) (n : Nat) (windows : List Nat) : IO Bool := do
  let (ts, t) ← timed fun _ => ((terms C n).run' 1).run
  IO.println s!"{C.name}: {n} terms, scalars below the order ({C.order.log2 + 1} bits), \
    made in {t} ms"
  IO.println "  window   ZMod (ms)   ZMod, parallel (ms)   Montgomery (ms)"
  let mut first : Option (SWPoint C.E) := none
  let mut ok := true
  for c in windows do
    let (a, ta) ← timed fun _ => C.zmod c ts
    let (b, tb) ← timed fun _ => C.zmodPar c ts
    let (m, tm) ← timed fun _ => C.mont c ts
    let r := first.getD a
    first := some r
    let same := a = r ∧ b = r ∧ m = r
    ok := ok && decide same
    IO.println s!"  {c}   {ta}   {tb}   {tm}{if same then "" else "   DISAGREE"}"
  return ok

/-- Time both curves; the executable is `MsmExe/Bench.lean`. A window of zero bits is refused before
anything is timed: every MSM returns the identity at it, whatever the terms, so its row says nothing
and, as the first, would make the rows after it disagree. -/
def benchMain (args : List String) : IO UInt32 := do
  let ns := args.filterMap (·.toNat?)
  let n := ns.headD 20000
  let windows := if ns.tail.isEmpty then [8, 10, 11, 12, 13] else ns.tail
  if windows.contains 0 then
    IO.eprintln "msm-bench: a window must be at least 1"
    return 2
  let a ← bench vesta n windows
  let b ← bench pallas n windows
  return if a && b then 0 else 1

end MsmTest
