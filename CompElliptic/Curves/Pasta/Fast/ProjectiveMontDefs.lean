/-
Copyright (c) 2026 CompElliptic Contributors. All rights reserved.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Gregor Mitscha-Baude
-/
import CompElliptic.Curves.Pasta.Fast.PastaFq
import CompElliptic.Curves.Pasta.Fast.ProjectiveMont.Digit
import CompElliptic.Curves.Pasta.Fast.ParMap

/-!
# Vesta projective point arithmetic over Montgomery limbs: runtime definitions

The projective Vesta arithmetic of `CompElliptic.Curves.Pasta.Fast.Projective` and the Pippenger
schedules of `CompElliptic.Curves.Pasta.Fast.MsmProj` on four-limb Montgomery residues, for
compiled code; there are no proofs here. The schedules are transcribed operation for operation. The
addition computes the three coordinates of the closed forms from shared products: 14 products,
against 59 in the closed forms written out. Its field operations are CompPoly's, inlined, with each
result's limbs read off at once (`PastaFq.lean`), so it allocates its three coordinates and the
point and nothing else. Its branches make it exceed the default heartbeats of the code generator.
It is not inlined itself: with it inlined, `accStep` and `scatterStep` exceed the code generator's
recursion depth. Every operation is proven to compute its `𝔽_q`-valued
counterpart in `CompElliptic.Curves.Pasta.Fast.ProjectiveMontEquiv`, the schedules through the
generic proof of `CompElliptic.Curves.Pasta.Fast.ProjectiveMont.Core`. The MSM takes its scalars as
four 64-bit limbs, whose window digits it reads with word operations at a window of at most 32 bits
(`ProjectiveMont.Core.digit`).

The window values of an MSM are independent of each other. From 64 terms on (`parTerms`), the MSM
computes each as a task of its own (`Msm.parMap`, which is `List.map`), on the worker threads of
the runtime when it has any; below, one after the other. It folds them on the calling thread.

The `Fast` interfaces are provisional: they are not guaranteed to remain public, and
may be folded into the existing API or otherwise changed incompatibly.
-/

namespace CompElliptic.Curves.Pasta.Fast.ProjectiveMont

open Montgomery.Native64x4 (Limbs4)
open CompElliptic.Curves.Pasta.Fast.VestaFq

/-- A projective point in `(X : Y : Z)` coordinates, each coordinate a four-limb Montgomery
residue of the Vesta base field. -/
structure PM where
  /-- The `X` coordinate. -/
  X : Limbs4
  /-- The `Y` coordinate. -/
  Y : Limbs4
  /-- The `Z` coordinate. -/
  Z : Limbs4
deriving DecidableEq

namespace PM

/-- `Array.get!`/`set!` need a default; the projective identity is the right one. -/
instance : Inhabited PM := ⟨⟨zero, one, zero⟩⟩

/-- The Montgomery residue of `15` (`b3 = 3b` for Vesta). -/
def c15 : Limbs4 := ofNat 15

set_option maxHeartbeats 800000 in
set_option maxRecDepth 15000 in
/-- Renes–Costello–Batina complete addition (`add-2015-rcb`, `a = 0`, `b3 = 15`), on
Montgomery limbs: the three coordinates of the closed forms from shared products, 12 products and
2 by `b3`. -/
def padd (P Q : PM) : PM :=
  let t0 := mul P.X Q.X
  let t1 := mul P.Y Q.Y
  let t2 := mul P.Z Q.Z
  -- `X₁Y₂ + X₂Y₁`, `Y₁Z₂ + Y₂Z₁`, `X₁Z₂ + X₂Z₁`
  let xy := sub (mul (add P.X P.Y) (add Q.X Q.Y)) (add t0 t1)
  let yz := sub (mul (add P.Y P.Z) (add Q.Y Q.Z)) (add t1 t2)
  let xz := sub (mul (add P.X P.Z) (add Q.X Q.Z)) (add t0 t2)
  let x3 := add (add t0 t0) t0
  let bz := mul c15 t2
  let s := add t1 bz
  let d := sub t1 bz
  let bxz := mul c15 xz
  ⟨sub (mul xy d) (mul yz bxz), add (mul d s) (mul bxz x3), add (mul s yz) (mul x3 xy)⟩

/-- The projective identity `𝒪 = (0 : 1 : 0)`. -/
def pid : PM := ⟨zero, one, zero⟩

/-! ## Group kernels

Mirroring `MsmProj`'s schedules step for step: only the interpretation of a coordinate changes,
never the schedule, so the correctness proofs stay structural inductions. -/

/-- Fixed 256-step LSB-first double-and-add ladder. -/
def pnsmul (n : Nat) (p : PM) : PM :=
  (List.range 256).foldl
    (fun (st : PM × PM) i =>
      let acc := if (n >>> i) &&& 1 = 1 then padd st.1 st.2 else st.1
      (acc, padd st.2 st.2))
    (pid, p) |>.1

/-- One Array-scatter step (mirrors `MsmProj.pscatterStep`). -/
def scatterStep (a : Array PM) (p : Nat × PM) : Array PM :=
  if p.1 = 0 then a else a.modify (p.1 - 1) (fun v => padd v p.2)

/-- Scatter a digit-tagged point list into its `base − 1` buckets in ONE pass. -/
def bucketScatter (base : Nat) (dp : List (Nat × PM)) : Array PM :=
  dp.foldl scatterStep (Array.replicate (base - 1) pid)

/-- One step of the bucket downsweep (mirrors `MsmProj.paccStep`). -/
def accStep (a : PM) (p : PM × PM) : PM × PM := (padd p.1 a, padd p.2 (padd p.1 a))

/-- The window-`i` value at width `c`, from the digits `ProjectiveMont.Core.digit c i` of the
four-limb scalars (mirrors `MsmProj.pwindowValueFast` in base `2 ^ c`). -/
def windowValue (c i : Nat) (terms : List (Limbs4 × PM)) : PM :=
  (List.foldr accStep (pid, pid)
    (bucketScatter (2 ^ c) (terms.map fun t => (ProjectiveMont.Core.digit c i t.1, t.2))).toList).2

/-- `c`-fold doubling — the `2 ^ c •` Horner step between adjacent windows. -/
def pdoublings (c : Nat) (p : PM) : PM := (List.range c).foldl (fun a _ => padd a a) p

/-- The fewest terms at which `msm` computes its window values as tasks: a window of 64 terms is
about 80 additions at `c = 3`, and a window of one term a few. -/
private def parTerms : Nat := 64

/-- Windowed Pippenger MSM over four-limb scalars, window `c` (mirrors
`MsmProj.pippengerProjScatter`, with the window count fixed at `⌈256 / c⌉` and the `2 ^ c •` step
spelled as `c` doublings). From `parTerms` terms on, the window values are tasks (`Msm.parMap`). -/
def msm (c : Nat) (terms : List (Limbs4 × PM)) : PM :=
  let numWindows := (256 + c - 1) / c
  let window := fun i => windowValue c i terms
  (if parTerms ≤ terms.length then Msm.parMap window (List.range numWindows)
    else (List.range numWindows).map window).foldr
    (fun v acc => padd (pdoublings c acc) v) pid

/-- Projective negation: `-(X : Y : Z) = (X : −Y : Z)`. -/
@[inline] def pneg (p : PM) : PM := ⟨p.X, sub zero p.Y, p.Z⟩

end PM

end CompElliptic.Curves.Pasta.Fast.ProjectiveMont
