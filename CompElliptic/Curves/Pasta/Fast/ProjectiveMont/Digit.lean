/-
Copyright (c) 2026 CompElliptic Contributors. All rights reserved.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Gregor Mitscha-Baude
-/
import CompPoly.Fields.Montgomery.Native64x4Defs

/-!
# Window digits of four-limb scalars: runtime definitions

The Pippenger MSMs over Montgomery limbs (`ProjectiveMont/Core.lean`, `ProjectiveMontDefs.lean`,
`ProjectiveMontPallasDefs.lean`) take their scalars as four 64-bit limbs and read the digit of each
window off the limbs. For a window of at most 32 bits with an index below 256, which covers every
window of an MSM at such a width, the digit is read with word shifts and masks, with no arithmetic
on natural numbers; any other window takes the natural-number formula. There are no proofs here:
`ProjectiveMont/Core.lean` proves `digit c i w = w.toNat / (2 ^ c) ^ i % 2 ^ c` (`Core.digit_eq`).

It imports only CompPoly's definitions, which import nothing, so that an executable that uses the
kernels does not link Mathlib.

The `Fast` interfaces are provisional: they are not guaranteed to remain public, and
may be folded into the existing API or otherwise changed incompatibly.
-/

namespace CompElliptic.Curves.Pasta.Fast.ProjectiveMont.Core

open Montgomery.Native64x4 (Limbs4)

/-- The 64 bits of `w` from bit `32 q`: `w.toNat / 2 ^ (32 q) % 2 ^ 64`. -/
@[inline] def wordAt (w : Limbs4) (q : UInt64) : UInt64 :=
  match q with
  | 0 => w.l0
  | 1 => (w.l0 >>> 32) + (w.l1 <<< 32)
  | 2 => w.l1
  | 3 => (w.l1 >>> 32) + (w.l2 <<< 32)
  | 4 => w.l2
  | 5 => (w.l2 >>> 32) + (w.l3 <<< 32)
  | 6 => w.l3
  | 7 => w.l3 >>> 32
  | _ => 0

/-- The digit of window `i` at width `c`, the bits `[c i, c i + c)` of `w`:
`w.toNat / (2 ^ c) ^ i % 2 ^ c`. -/
@[inline] def digit (c i : Nat) (w : Limbs4) : Nat :=
  if c ≤ 32 ∧ i < 256 then
    let s := c.toUInt64 * i.toUInt64
    ((wordAt w (s >>> 5) >>> (s &&& 31)) &&& ((1 <<< c.toUInt64) - 1)).toNat
  else w.toNat / (2 ^ c) ^ i % 2 ^ c

end CompElliptic.Curves.Pasta.Fast.ProjectiveMont.Core
