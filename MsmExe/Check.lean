/-
Copyright (c) 2026 CompElliptic Contributors. All rights reserved.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Gregor Mitscha-Baude
-/
import MsmTest.Check

/-!
# The executable `msm-check`

Only the entry point of the agreement check in `MsmTest/Check.lean`. It is outside the `MsmTest`
library, because each executable has a `main`, and two modules with one cannot be imported or linked
together.
-/

/-- The entry point. -/
def main (args : List String) : IO UInt32 := MsmTest.checkMain args
