/-
Copyright (c) 2026 CompElliptic Contributors. All rights reserved.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Gregor Mitscha-Baude
-/
import MsmTest.Bench

/-!
# The executable `msm-bench`

Only the entry point of the timings in `MsmTest/Bench.lean`. It is outside the `MsmTest`
library, because each executable has a `main`, and two modules with one cannot be imported or linked
together.
-/

/-- The entry point. -/
def main (args : List String) : IO UInt32 := MsmTest.benchMain args
