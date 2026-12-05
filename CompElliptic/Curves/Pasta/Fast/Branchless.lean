/-
Copyright (c) 2026 CompElliptic Contributors. All rights reserved.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Gregor Mitscha-Baude
-/
import CompPoly.Fields.Montgomery.Native64x4Defs

/-!
# Four-limb Montgomery arithmetic with carries and selections as words

CompPoly's modular addition and subtraction and its CIOS Montgomery multiplication on four 64-bit
limbs (`Montgomery.Native64x4.add`, `sub`, `mul`), generic in the modulus `q` and in `negInv`,
with CompPoly's add-with-carry chains and its four CIOS rounds operation for operation. Two things
are computed without a branch:

* a carry or a borrow is a comparison read as a word, `(decide (x < y)).toUInt64`;
* the result is selected limb by limb from both candidates by a mask, `y ^^^ ((x ^^^ y) &&& m)`
  with `m = 0 - k` for a word `k` that is `0` or `1`, itself from comparisons read as words, so the
  subtraction always computes the difference plus `q`.

CompPoly's operations end in an `if` between two `Limbs4` constructors, whose result reaches what
follows as an object even when the operation is inlined. Here it is a constructor of four words, so
an inlined operation whose result is read limb by limb allocates nothing.

Each equals CompPoly's for all arguments (`add_eq`, `sub_eq`, `mul_eq`), so CompPoly's theorems
apply after those equalities; the proofs use Lean's core only. The module imports only CompPoly's
definitions, which import nothing, so that an executable that uses the kernels does not link
Mathlib.

The `Fast` interfaces are provisional: they are not guaranteed to remain public, and
may be folded into the existing API or otherwise changed incompatibly.
-/

namespace CompElliptic.Curves.Pasta.Fast.Branchless

open Montgomery
open Montgomery.Native64x4 (Limbs4 State5 State6 mulHi montM)

/-! ## Word helpers -/

/-- `if x < y then 1 else 0`, without a branch. -/
@[inline] private def ltBit (x y : UInt64) : UInt64 := (decide (x < y)).toUInt64

/-- `Native64x4.adc`, its carry by `ltBit`. -/
@[inline] private def adc (x y c : UInt64) : UInt64 × UInt64 :=
  let s := x + y
  let s' := s + c
  (s', ltBit s x + ltBit s' s)

/-- `Native64x4.sbb`, its borrow by `ltBit`. -/
@[inline] private def sbb (x y b : UInt64) : UInt64 × UInt64 :=
  let d := x - y
  (d - b, ltBit x y + ltBit d b)

/-- `Native64x4.mac`, its carry by `ltBit`. -/
@[inline] private def mac (t a b c : UInt64) : UInt64 × UInt64 :=
  let s := t + a * b
  let s' := s + c
  (s', mulHi a b + ltBit s t + ltBit s' s)

/-- `1` if `c ≠ 0` or `bo = 0`, else `0`: `ltBit 0 c ||| ltBit bo 1`. -/
@[inline] private def carryOrNoBorrow (c bo : UInt64) : UInt64 := ltBit 0 c ||| ltBit bo 1

/-- `⟨x₀, x₁, x₂, x₃⟩` if `k = 1`, `⟨y₀, y₁, y₂, y₃⟩` if `k = 0`: each limb
`y ^^^ ((x ^^^ y) &&& m)`, `m = 0 - k`. -/
@[inline] private def sel (k : UInt64) (x0 x1 x2 x3 y0 y1 y2 y3 : UInt64) : Limbs4 :=
  let m : UInt64 := 0 - k
  ⟨y0 ^^^ ((x0 ^^^ y0) &&& m), y1 ^^^ ((x1 ^^^ y1) &&& m), y2 ^^^ ((x2 ^^^ y2) &&& m),
    y3 ^^^ ((x3 ^^^ y3) &&& m)⟩

private theorem ltBit_eq (x y : UInt64) : ltBit x y = if x < y then 1 else 0 := by
  simp only [ltBit, Bool.toUInt64, decide_eq_true_eq]

private theorem adc_eq : adc = Native64x4.adc := by
  funext x y c
  simp only [adc, Native64x4.adc, ltBit_eq]

private theorem sbb_eq : sbb = Native64x4.sbb := by
  funext x y b
  simp only [sbb, Native64x4.sbb, ltBit_eq]

private theorem mac_eq : mac = Native64x4.mac := by
  funext t a b c
  simp only [mac, Native64x4.mac, ltBit_eq]

private theorem ltBit_one (bo : UInt64) : ltBit bo 1 = (bo == 0).toUInt64 := by
  have h : decide (bo < 1) = (bo == 0) := by
    by_cases hb : bo = 0 <;> simp [hb, UInt64.lt_one_iff]
  rw [ltBit, h]

private theorem carryOrNoBorrow_eq (c bo : UInt64) :
    carryOrNoBorrow c bo = (c != 0 || bo == 0).toUInt64 := by
  have hc : decide (0 < c) = (c != 0) := by
    by_cases h : c = 0 <;> simp [h, UInt64.pos_iff_ne_zero]
  rw [carryOrNoBorrow, ltBit_one, ltBit, hc]
  cases c != 0 <;> cases bo == 0 <;> rfl

private theorem sel_eq (k : Bool) (x0 x1 x2 x3 y0 y1 y2 y3 : UInt64) :
    sel k.toUInt64 x0 x1 x2 x3 y0 y1 y2 y3 =
      if k then ⟨x0, x1, x2, x3⟩ else ⟨y0, y1, y2, y3⟩ := by
  have h (x y : UInt64) : y ^^^ (x ^^^ y) = x := by
    rw [UInt64.xor_comm x y, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
  cases k
  · simp only [sel, Bool.toUInt64, Bool.false_eq_true, ite_false, UInt64.sub_zero,
      UInt64.and_zero, UInt64.xor_zero]
  · simp only [sel, Bool.toUInt64, ite_true, UInt64.zero_sub, UInt64.and_neg_one, h]

/-! ## Limbwise addition and subtraction -/

/-- `Native64x4.addLimbs` on this module's `adc`. -/
@[inline] private def addLimbs (a b : Limbs4) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let (s0, c) := adc a.l0 b.l0 0
  let (s1, c) := adc a.l1 b.l1 c
  let (s2, c) := adc a.l2 b.l2 c
  let (s3, c) := adc a.l3 b.l3 c
  (s0, s1, s2, s3, c)

/-- `Native64x4.subLimbs` on this module's `sbb`. -/
@[inline] private def subLimbs (a b : Limbs4) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let (d0, bo) := sbb a.l0 b.l0 0
  let (d1, bo) := sbb a.l1 b.l1 bo
  let (d2, bo) := sbb a.l2 b.l2 bo
  let (d3, bo) := sbb a.l3 b.l3 bo
  (d0, d1, d2, d3, bo)

private theorem addLimbs_eq : addLimbs = Native64x4.addLimbs := by
  funext a b
  unfold addLimbs Native64x4.addLimbs
  rw [adc_eq]

private theorem subLimbs_eq : subLimbs = Native64x4.subLimbs := by
  funext a b
  unfold subLimbs Native64x4.subLimbs
  rw [sbb_eq]

/-! ## Field operations -/

/-- `Native64x4.add`: `s - q` if `s = a + b` carries or `s ≥ q`, else `s`. -/
@[inline] def add (q a b : Limbs4) : Limbs4 :=
  let (s0, s1, s2, s3, c) := addLimbs a b
  let (d0, d1, d2, d3, bo) := subLimbs ⟨s0, s1, s2, s3⟩ q
  sel (carryOrNoBorrow c bo) d0 d1 d2 d3 s0 s1 s2 s3

/-- `Native64x4.sub`: `a - b` if it does not borrow, else `a - b + q`. -/
@[inline] def sub (q a b : Limbs4) : Limbs4 :=
  let (d0, d1, d2, d3, bo) := subLimbs a b
  let (r0, r1, r2, r3, _) := addLimbs ⟨d0, d1, d2, d3⟩ q
  sel (ltBit bo 1) d0 d1 d2 d3 r0 r1 r2 r3

theorem add_eq (q a b : Limbs4) : add q a b = Native64x4.add q a b := by
  unfold add Native64x4.add
  rw [addLimbs_eq, subLimbs_eq]
  rcases Native64x4.addLimbs a b with ⟨s0, s1, s2, s3, c⟩
  dsimp only
  rcases Native64x4.subLimbs ⟨s0, s1, s2, s3⟩ q with ⟨d0, d1, d2, d3, bo⟩
  dsimp only
  rw [carryOrNoBorrow_eq, sel_eq]
  cases c != 0 <;> cases bo == 0 <;> rfl

theorem sub_eq (q a b : Limbs4) : sub q a b = Native64x4.sub q a b := by
  unfold sub Native64x4.sub
  rw [addLimbs_eq, subLimbs_eq]
  rcases Native64x4.subLimbs a b with ⟨d0, d1, d2, d3, bo⟩
  dsimp only
  rcases Native64x4.addLimbs ⟨d0, d1, d2, d3⟩ q with ⟨r0, r1, r2, r3, _⟩
  dsimp only
  rw [ltBit_one, sel_eq]

/-! ## CIOS multiplication -/

/-- `Native64x4.mulAccum` on this module's `mac` and `adc`. -/
@[inline] private def mulAccum (a : Limbs4) (bi : UInt64) (t : State5) : State6 :=
  let (s0, k) := mac t.t0 a.l0 bi 0
  let (s1, k) := mac t.t1 a.l1 bi k
  let (s2, k) := mac t.t2 a.l2 bi k
  let (s3, k) := mac t.t3 a.l3 bi k
  let (s4, s5) := adc t.t4 k 0
  ⟨s0, s1, s2, s3, s4, s5⟩

/-- `Native64x4.mulReduce` on this module's `mac` and `adc`. -/
@[inline] private def mulReduce (q : Limbs4) (negInv : UInt64) (s : State6) : State5 :=
  let m := montM s.t0 negInv
  let (_, u) := mac s.t0 m q.l0 0
  let (t0, u) := mac s.t1 m q.l1 u
  let (t1, u) := mac s.t2 m q.l2 u
  let (t2, u) := mac s.t3 m q.l3 u
  let (t3, u) := adc s.t4 u 0
  ⟨t0, t1, t2, t3, s.t5 + u⟩

/-- `Native64x4.mulRound`: `mulReduce q negInv (mulAccum a bi t)`. -/
@[inline] private def mulRound (q : Limbs4) (negInv : UInt64) (a : Limbs4) (bi : UInt64)
    (t : State5) : State5 :=
  mulReduce q negInv (mulAccum a bi t)

/-- `Native64x4.condSubWide`: `t - q` if the head limb is set or `t ≥ q`, else the low limbs. -/
@[inline] private def condSubWide (q : Limbs4) (t : State5) : Limbs4 :=
  let (d0, d1, d2, d3, bo) := subLimbs t.toLimbs4 q
  sel (carryOrNoBorrow t.t4 bo) d0 d1 d2 d3 t.t0 t.t1 t.t2 t.t3

/-- `Native64x4.mul`: four CIOS rounds, then `condSubWide`. -/
@[inline] def mul (q : Limbs4) (negInv : UInt64) (a b : Limbs4) : Limbs4 :=
  let t := mulRound q negInv a b.l0 Native64x4.State5.zero
  let t := mulRound q negInv a b.l1 t
  let t := mulRound q negInv a b.l2 t
  let t := mulRound q negInv a b.l3 t
  condSubWide q t

private theorem mulRound_eq : mulRound = Native64x4.mulRound := by
  funext q negInv a bi t
  unfold mulRound Native64x4.mulRound mulAccum Native64x4.mulAccum mulReduce Native64x4.mulReduce
  rw [mac_eq, adc_eq]

private theorem condSubWide_eq : condSubWide = Native64x4.condSubWide := by
  funext q t
  unfold condSubWide Native64x4.condSubWide
  rw [subLimbs_eq]
  rcases Native64x4.subLimbs t.toLimbs4 q with ⟨d0, d1, d2, d3, bo⟩
  dsimp only
  rw [carryOrNoBorrow_eq, sel_eq]
  cases t.t4 != 0 <;> cases bo == 0 <;> rfl

theorem mul_eq (q : Limbs4) (negInv : UInt64) (a b : Limbs4) :
    mul q negInv a b = Native64x4.mul q negInv a b := by
  unfold mul Native64x4.mul
  rw [mulRound_eq, condSubWide_eq]

end CompElliptic.Curves.Pasta.Fast.Branchless
