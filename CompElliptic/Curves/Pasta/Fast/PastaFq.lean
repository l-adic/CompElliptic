/-
Copyright (c) 2026 CompElliptic Contributors. All rights reserved.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Gregor Mitscha-Baude
-/
import CompPoly.Fields.Montgomery.Native64x4Defs

/-!
# The Pasta base fields over Montgomery limbs: entry points

CompPoly's four-limb Montgomery arithmetic at its two Pasta base fields, as monomorphic functions on
raw limbs, for the point kernels `ProjectiveMontDefs.lean` and `ProjectiveMontPallasDefs.lean`.

It imports only CompPoly's definitions, which import nothing, so that an executable that uses the
kernels does not link Mathlib. The constants are those of CompPoly's `Mont64x4Field` instances
(`CompPoly.Fields.Pasta.Fast`), which `ProjectiveMontEquiv.lean` and
`ProjectiveMontPallasEquiv.lean` check.

`mul` and `square` are not inlined, unlike the other operations: the point formulas make dozens of
products, and inlined, their carry chains exceed the compiler's budget for one definition.

The `Fast` interfaces are provisional: they are not guaranteed to remain public, and
may be folded into the existing API or otherwise changed incompatibly.
-/

namespace CompElliptic.Curves.Pasta.Fast

open Montgomery
open Montgomery.Native64x4 (Limbs4)

namespace VestaFq

/-- The Vesta base field modulus in four 64-bit limbs. -/
def modulusLimbs : Limbs4 := ⟨0x8c46eb2100000001, 0x224698fc0994a8dd, 0x0, 0x4000000000000000⟩

/-- `2 ^ 256 mod q`, the Montgomery representation of one. -/
def rModModulus : Limbs4 :=
  ⟨0x5b2b3e9cfffffffd, 0x992c350be3420567, 0xffffffffffffffff, 0x3fffffffffffffff⟩

/-- `(2 ^ 256) ^ 2 mod q`, used to enter Montgomery form. -/
def r2ModModulus : Limbs4 :=
  ⟨0xfc9678ff0000000f, 0x67bb433d891a16e3, 0x7fae231004ccf590, 0x96d41af7ccfdaa9⟩

/-- `-q⁻¹ mod 2 ^ 64`. -/
def negInv : UInt64 := 0x8c46eb20ffffffff

/-- Montgomery-form zero. -/
def zero : Limbs4 := Limbs4.zero

/-- Montgomery-form one. -/
def one : Limbs4 := rModModulus

/-- Modular addition in the Vesta base field. -/
@[inline] def add (a b : Limbs4) : Limbs4 := Native64x4.add modulusLimbs a b

/-- Modular subtraction in the Vesta base field. -/
@[inline] def sub (a b : Limbs4) : Limbs4 := Native64x4.sub modulusLimbs a b

/-- Modular negation in the Vesta base field. -/
@[inline] def neg (a : Limbs4) : Limbs4 := Native64x4.neg modulusLimbs a

/-- Montgomery multiplication in the Vesta base field. -/
def mul (a b : Limbs4) : Limbs4 := Native64x4.mul modulusLimbs negInv a b

/-- Montgomery squaring in the Vesta base field. -/
def square (a : Limbs4) : Limbs4 := Native64x4.square modulusLimbs negInv a

/-- Enter Montgomery form from a canonical natural number below `q`. -/
@[inline] def ofNat (n : Nat) : Limbs4 :=
  Native64x4.mul modulusLimbs negInv (Limbs4.ofNat n) r2ModModulus

/-- Leave Montgomery form: the canonical limb representative. -/
@[inline] def toLimbs4 (a : Limbs4) : Limbs4 :=
  Native64x4.mul modulusLimbs negInv a Limbs4.one

end VestaFq

namespace PallasFq

/-- The Pallas base field modulus in four 64-bit limbs. -/
def modulusLimbs : Limbs4 := ⟨0x992d30ed00000001, 0x224698fc094cf91b, 0x0, 0x4000000000000000⟩

/-- `2 ^ 256 mod p`, the Montgomery representation of one. -/
def rModModulus : Limbs4 :=
  ⟨0x34786d38fffffffd, 0x992c350be41914ad, 0xffffffffffffffff, 0x3fffffffffffffff⟩

/-- `(2 ^ 256) ^ 2 mod p`, used to enter Montgomery form. -/
def r2ModModulus : Limbs4 :=
  ⟨0x8c78ecb30000000f, 0xd7d30dbd8b0de0e7, 0x7797a99bc3c95d18, 0x96d41af7b9cb714⟩

/-- `-p⁻¹ mod 2 ^ 64`. -/
def negInv : UInt64 := 0x992d30ecffffffff

/-- Montgomery-form zero. -/
def zero : Limbs4 := Limbs4.zero

/-- Montgomery-form one. -/
def one : Limbs4 := rModModulus

/-- Modular addition in the Pallas base field. -/
@[inline] def add (a b : Limbs4) : Limbs4 := Native64x4.add modulusLimbs a b

/-- Modular subtraction in the Pallas base field. -/
@[inline] def sub (a b : Limbs4) : Limbs4 := Native64x4.sub modulusLimbs a b

/-- Modular negation in the Pallas base field. -/
@[inline] def neg (a : Limbs4) : Limbs4 := Native64x4.neg modulusLimbs a

/-- Montgomery multiplication in the Pallas base field. -/
def mul (a b : Limbs4) : Limbs4 := Native64x4.mul modulusLimbs negInv a b

/-- Montgomery squaring in the Pallas base field. -/
def square (a : Limbs4) : Limbs4 := Native64x4.square modulusLimbs negInv a

/-- Enter Montgomery form from a canonical natural number below `p`. -/
@[inline] def ofNat (n : Nat) : Limbs4 :=
  Native64x4.mul modulusLimbs negInv (Limbs4.ofNat n) r2ModModulus

/-- Leave Montgomery form: the canonical limb representative. -/
@[inline] def toLimbs4 (a : Limbs4) : Limbs4 :=
  Native64x4.mul modulusLimbs negInv a Limbs4.one

end PallasFq

end CompElliptic.Curves.Pasta.Fast
