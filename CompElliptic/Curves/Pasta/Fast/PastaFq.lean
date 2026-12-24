/-
Copyright (c) 2026 CompElliptic Contributors. All rights reserved.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Gregor Mitscha-Baude
-/
import CompPoly.Fields.Montgomery.Native64x4Defs

/-!
# The Pasta base fields over Montgomery limbs: entry points

Four-limb Montgomery arithmetic at the two Pasta base fields, as monomorphic functions on raw limbs,
for the point kernels `ProjectiveMontDefs.lean` and `ProjectiveMontPallasDefs.lean`.

`add`, `sub` and `mul` are CompPoly's on limbs given one by one (`Native64x4.Scalar.add`, `sub`,
`mul`) at the field's modulus, and `square` is CompPoly's `Native64x4.squareCached`, each with its
four result limbs read off at once; `neg` is `sub 0 a`. Each is CompPoly's `Native64x4` operation by
definition (`Mont.add_eq`, `sub_eq`, `mul_eq`, `square_eq`). They are inlined, and a result whose
limbs are read off at once reaches what follows as four words: a point addition, with its 14
products inlined, allocates no field element but its three coordinates. Entering and leaving
Montgomery form (`ofNat`, `toLimbs4`) is a product, by `(2 ^ 256) ^ 2 mod q` and by `1`.

It imports only CompPoly's definitions, which import nothing, so that an executable that uses the
kernels does not link Mathlib. The constants are those of CompPoly's `Mont64x4Field` instances
(`CompPoly.Fields.Pasta.Fast`), which `ProjectiveMontEquiv.lean` and
`ProjectiveMontPallasEquiv.lean` check.

The `Fast` interfaces are provisional: they are not guaranteed to remain public, and
may be folded into the existing API or otherwise changed incompatibly.
-/

namespace CompElliptic.Curves.Pasta.Fast

open Montgomery
open Montgomery.Native64x4 (Limbs4)

/-! ## CompPoly's operations, the result limbs read off at once -/

namespace Mont

/-- `Native64x4.Scalar.add` at the modulus `q`. -/
@[inline] def add (q a b : Limbs4) : Limbs4 :=
  let (r0, r1, r2, r3) :=
    Native64x4.Scalar.add q.l0 q.l1 q.l2 q.l3 a.l0 a.l1 a.l2 a.l3 b.l0 b.l1 b.l2 b.l3
  ⟨r0, r1, r2, r3⟩

/-- `Native64x4.Scalar.sub` at the modulus `q`. -/
@[inline] def sub (q a b : Limbs4) : Limbs4 :=
  let (r0, r1, r2, r3) :=
    Native64x4.Scalar.sub q.l0 q.l1 q.l2 q.l3 a.l0 a.l1 a.l2 a.l3 b.l0 b.l1 b.l2 b.l3
  ⟨r0, r1, r2, r3⟩

/-- `Native64x4.Scalar.mul` at the modulus `q`. -/
@[inline] def mul (q : Limbs4) (negInv : UInt64) (a b : Limbs4) : Limbs4 :=
  let (r0, r1, r2, r3) :=
    Native64x4.Scalar.mul q.l0 q.l1 q.l2 q.l3 negInv a.l0 a.l1 a.l2 a.l3 b.l0 b.l1 b.l2 b.l3
  ⟨r0, r1, r2, r3⟩

/-- `Native64x4.squareCached` at the modulus `q`. -/
@[inline] def square (q : Limbs4) (negInv : UInt64) (a : Limbs4) : Limbs4 :=
  let r := Native64x4.squareCached q negInv a
  ⟨r.l0, r.l1, r.l2, r.l3⟩

theorem add_eq (q a b : Limbs4) : add q a b = Native64x4.add q a b := rfl

theorem sub_eq (q a b : Limbs4) : sub q a b = Native64x4.sub q a b := rfl

theorem mul_eq (q : Limbs4) (negInv : UInt64) (a b : Limbs4) :
    mul q negInv a b = Native64x4.mul q negInv a b := rfl

theorem square_eq (q : Limbs4) (negInv : UInt64) (a : Limbs4) :
    square q negInv a = Native64x4.squareCached q negInv a := rfl

end Mont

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
@[inline] def add (a b : Limbs4) : Limbs4 := Mont.add modulusLimbs a b

/-- Modular subtraction in the Vesta base field. -/
@[inline] def sub (a b : Limbs4) : Limbs4 := Mont.sub modulusLimbs a b

/-- Modular negation in the Vesta base field: `0 - a`. -/
@[inline] def neg (a : Limbs4) : Limbs4 := sub zero a

/-- Montgomery multiplication in the Vesta base field. -/
@[inline] def mul (a b : Limbs4) : Limbs4 := Mont.mul modulusLimbs negInv a b

/-- Montgomery squaring in the Vesta base field. -/
@[inline] def square (a : Limbs4) : Limbs4 := Mont.square modulusLimbs negInv a

/-- Enter Montgomery form from a canonical natural number below `q`. -/
@[inline] def ofNat (n : Nat) : Limbs4 := mul (Limbs4.ofNat n) r2ModModulus

/-- Leave Montgomery form: the canonical limb representative. -/
@[inline] def toLimbs4 (a : Limbs4) : Limbs4 := mul a Limbs4.one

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
@[inline] def add (a b : Limbs4) : Limbs4 := Mont.add modulusLimbs a b

/-- Modular subtraction in the Pallas base field. -/
@[inline] def sub (a b : Limbs4) : Limbs4 := Mont.sub modulusLimbs a b

/-- Modular negation in the Pallas base field: `0 - a`. -/
@[inline] def neg (a : Limbs4) : Limbs4 := sub zero a

/-- Montgomery multiplication in the Pallas base field. -/
@[inline] def mul (a b : Limbs4) : Limbs4 := Mont.mul modulusLimbs negInv a b

/-- Montgomery squaring in the Pallas base field. -/
@[inline] def square (a : Limbs4) : Limbs4 := Mont.square modulusLimbs negInv a

/-- Enter Montgomery form from a canonical natural number below `p`. -/
@[inline] def ofNat (n : Nat) : Limbs4 := mul (Limbs4.ofNat n) r2ModModulus

/-- Leave Montgomery form: the canonical limb representative. -/
@[inline] def toLimbs4 (a : Limbs4) : Limbs4 := mul a Limbs4.one

end PallasFq

end CompElliptic.Curves.Pasta.Fast
