/-
Copyright (c) 2026 CompElliptic Contributors. All rights reserved.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Gregor Mitscha-Baude
-/
import CompPoly.Fields.Montgomery.Native64x8Defs

/-!
# The Pasta base fields over Montgomery limbs: entry points

CompPoly's eight-limb Montgomery arithmetic at its two Pasta base fields, as monomorphic functions on
raw limbs, for the point kernels `ProjectiveMontDefs.lean` and `ProjectiveMontPallasDefs.lean`.

It imports only CompPoly's definitions, which import nothing, so that an executable that uses the
kernels does not link Mathlib. The constants are those of CompPoly's `Mont64x8Field` instances
(`CompPoly.Fields.Pasta.Fast`), which `ProjectiveMontEquiv.lean` and
`ProjectiveMontPallasEquiv.lean` check.

The `Fast` interfaces are provisional: they are not guaranteed to remain public, and
may be folded into the existing API or otherwise changed incompatibly.
-/

namespace CompElliptic.Curves.Pasta.Fast

open Montgomery
open Montgomery.Native64x8 (Limbs8)

namespace VestaFq

/-- The Vesta base field modulus in eight 32-bit limbs. -/
def modulusLimbs : Limbs8 := ⟨0x1, 0x8c46eb21, 0x994a8dd, 0x224698fc, 0x0, 0x0, 0x0, 0x40000000⟩

/-- `2 ^ 256 mod q`, the Montgomery representation of one. -/
def rModModulus : Limbs8 :=
  ⟨0xfffffffd, 0x5b2b3e9c, 0xe3420567, 0x992c350b, 0xffffffff, 0xffffffff, 0xffffffff,
    0x3fffffff⟩

/-- `(2 ^ 256) ^ 2 mod q`, used to enter Montgomery form. -/
def r2ModModulus : Limbs8 :=
  ⟨0xf, 0xfc9678ff, 0x891a16e3, 0x67bb433d, 0x4ccf590, 0x7fae2310, 0x7ccfdaa9, 0x96d41af⟩

/-- `-q⁻¹ mod 2 ^ 32`. -/
def negInv : UInt64 := 0xffffffff

/-- Montgomery-form zero. -/
def zero : Limbs8 := Limbs8.zero

/-- Montgomery-form one. -/
def one : Limbs8 := rModModulus

/-- Modular addition in the Vesta base field. -/
@[inline] def add (a b : Limbs8) : Limbs8 := Native64x8.add modulusLimbs a b

/-- Modular subtraction in the Vesta base field. -/
@[inline] def sub (a b : Limbs8) : Limbs8 := Native64x8.sub modulusLimbs a b

/-- Modular negation in the Vesta base field. -/
@[inline] def neg (a : Limbs8) : Limbs8 := Native64x8.neg modulusLimbs a

/-- Montgomery multiplication in the Vesta base field. -/
@[inline] def mul (a b : Limbs8) : Limbs8 := Native64x8.mul modulusLimbs negInv a b

/-- Montgomery squaring in the Vesta base field. -/
@[inline] def square (a : Limbs8) : Limbs8 := Native64x8.mul modulusLimbs negInv a a

/-- Enter Montgomery form from a canonical natural number below `q`. -/
@[inline] def ofNat (n : Nat) : Limbs8 :=
  Native64x8.mul modulusLimbs negInv (Limbs8.ofNat n) r2ModModulus

/-- Leave Montgomery form: the canonical limb representative. -/
@[inline] def toLimbs8 (a : Limbs8) : Limbs8 :=
  Native64x8.mul modulusLimbs negInv a Limbs8.one

end VestaFq

namespace PallasFq

/-- The Pallas base field modulus in eight 32-bit limbs. -/
def modulusLimbs : Limbs8 := ⟨0x1, 0x992d30ed, 0x94cf91b, 0x224698fc, 0x0, 0x0, 0x0, 0x40000000⟩

/-- `2 ^ 256 mod p`, the Montgomery representation of one. -/
def rModModulus : Limbs8 :=
  ⟨0xfffffffd, 0x34786d38, 0xe41914ad, 0x992c350b, 0xffffffff, 0xffffffff, 0xffffffff,
    0x3fffffff⟩

/-- `(2 ^ 256) ^ 2 mod p`, used to enter Montgomery form. -/
def r2ModModulus : Limbs8 :=
  ⟨0xf, 0x8c78ecb3, 0x8b0de0e7, 0xd7d30dbd, 0xc3c95d18, 0x7797a99b, 0x7b9cb714, 0x96d41af⟩

/-- `-p⁻¹ mod 2 ^ 32`. -/
def negInv : UInt64 := 0xffffffff

/-- Montgomery-form zero. -/
def zero : Limbs8 := Limbs8.zero

/-- Montgomery-form one. -/
def one : Limbs8 := rModModulus

/-- Modular addition in the Pallas base field. -/
@[inline] def add (a b : Limbs8) : Limbs8 := Native64x8.add modulusLimbs a b

/-- Modular subtraction in the Pallas base field. -/
@[inline] def sub (a b : Limbs8) : Limbs8 := Native64x8.sub modulusLimbs a b

/-- Modular negation in the Pallas base field. -/
@[inline] def neg (a : Limbs8) : Limbs8 := Native64x8.neg modulusLimbs a

/-- Montgomery multiplication in the Pallas base field. -/
@[inline] def mul (a b : Limbs8) : Limbs8 := Native64x8.mul modulusLimbs negInv a b

/-- Montgomery squaring in the Pallas base field. -/
@[inline] def square (a : Limbs8) : Limbs8 := Native64x8.mul modulusLimbs negInv a a

/-- Enter Montgomery form from a canonical natural number below `p`. -/
@[inline] def ofNat (n : Nat) : Limbs8 :=
  Native64x8.mul modulusLimbs negInv (Limbs8.ofNat n) r2ModModulus

/-- Leave Montgomery form: the canonical limb representative. -/
@[inline] def toLimbs8 (a : Limbs8) : Limbs8 :=
  Native64x8.mul modulusLimbs negInv a Limbs8.one

end PallasFq

end CompElliptic.Curves.Pasta.Fast
