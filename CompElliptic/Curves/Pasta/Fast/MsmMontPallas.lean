/-
Copyright (c) 2026 CompElliptic Contributors. All rights reserved.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Gregor Mitscha-Baude
-/
import CompElliptic.Curves.Pasta.Fast.ProjectiveMontPallasEquiv
import CompElliptic.Curves.PastaOrder

/-!
# The Montgomery Pippenger MSM on affine points (Pallas)

`ProjectiveMontPallas.PM.msm` runs on Montgomery triples that the caller supplies. `msmMont` takes
affine points and natural scalars, converts the points into Montgomery form, runs that kernel, and
converts the result back; `msmMont_eq_msm` is its equality with the naive sum.

The kernel takes scalars of 256 bits as four 64-bit limbs, so each scalar is reduced modulo the
order of the group (`Pallas.card_eq`) and split into limbs once, before the sum. A scalar that is
already below the order is left as it is.

On no terms the kernel would still sweep the `2 ^ c − 1` empty buckets of every window, so `msmMont`
returns the identity without running it.

It is for compiled code. Under `#eval` and `#guard` the limbs run in the interpreter, which is slow;
there, use the `ZMod` MSM `MsmProjPallas.pippengerProjScatter`, which is the same sum. Import
`CompElliptic.Curves.Pasta.Fast.MsmProjPallas` for it.

The `Fast` interfaces are provisional: they are not guaranteed to remain public, and
may be folded into the existing API or otherwise changed incompatibly.
-/

namespace CompElliptic.Curves.Pasta.Fast.MsmMontPallas

open Montgomery.Native64x4
open CompElliptic.Curves.Pasta.Fast.Projective.Pallas
open CompElliptic.Curves.Pasta.Fast.ProjectiveMontPallas
open CompElliptic.Fields.Pasta (PALLAS_SCALAR_CARD)

/-! ## Conversions -/

/-- Enter Montgomery form, coordinatewise. -/
def ofPPal (P : PPal) : PM :=
  ⟨PallasFq.ofNat P.X.val, PallasFq.ofNat P.Y.val, PallasFq.ofNat P.Z.val⟩

/-- Leave Montgomery form, coordinatewise. -/
def toPPal (p : PM) : PPal :=
  ⟨((PallasFq.toLimbs4 p.X).toNat : Fp), ((PallasFq.toLimbs4 p.Y).toNat : Fp),
    ((PallasFq.toLimbs4 p.Z).toNat : Fp)⟩

theorem RM_ofPPal (P : PPal) : kernel.RM (ofPPal P) P := by
  refine ⟨?_, ?_⟩
  · -- The projections first: `WF` unified through them would unfold the limb arithmetic.
    show WFP (ofPPal P)
    simp only [WFP, ofPPal]
    exact ⟨wf_ofNat (ZMod.val_lt _), wf_ofNat (ZMod.val_lt _), wf_ofNat (ZMod.val_lt _)⟩
  simp only [toPPalM, ofPPal, montVal_ofNat (ZMod.val_lt _), ZMod.natCast_zmod_val]

theorem toPPal_eq {p : PM} (h : WFP p) : toPPal p = toPPalM p := by
  simp only [toPPal, toPPalM, natCast_toLimbs4 h.1, natCast_toLimbs4 h.2.1, natCast_toLimbs4 h.2.2]

/-! ## The MSM -/

/-- **Pallas' windowed Pippenger MSM over Montgomery limbs**, from affine points and natural scalars
to an affine point; `c` is the window.  On no terms the kernel does not run. -/
def msmMont (c : ℕ) (terms : List (ℕ × G)) : G :=
  if terms.isEmpty then 0
  else toAffine (toPPal (PM.msm c
    (terms.map fun t => (Limbs4.ofNat (t.1 % PALLAS_SCALAR_CARD), ofPPal (ofAffine t.2)))))

private theorem card_nsmul (P : G) : PALLAS_SCALAR_CARD • P = 0 := by
  rw [← Pallas.card_eq]; exact card_nsmul_eq_zero'

/-- **The Montgomery MSM equals the naive MSM** (`c ≥ 1`). -/
theorem msmMont_eq_msm (c : ℕ) (hc : 0 < c) (terms : List (ℕ × G)) :
    msmMont c terms = (terms.map fun t => t.1 • t.2).sum := by
  rw [msmMont]
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h, List.map_nil, List.sum_nil]
  obtain ⟨hwf, heq⟩ := kernel.msm_eq_sum Pallas.curve hA hB hy0 htwo card_nsmul (by decide)
    (by decide) ofPPal RM_ofPPal c hc terms
  rw [msm_eq, toPPal_eq hwf]
  exact heq

end CompElliptic.Curves.Pasta.Fast.MsmMontPallas
