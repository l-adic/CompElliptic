/-
Copyright (c) 2026 CompElliptic Contributors. All rights reserved.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Gregor Mitscha-Baude
-/
import CompElliptic.Curves.Pasta.Fast.ProjectiveMontEquiv
import CompElliptic.Curves.PastaOrder

/-!
# The Montgomery Pippenger MSM on affine points (Vesta)

`ProjectiveMont.PM.msm` runs on Montgomery triples that the caller supplies. `msmMont` takes affine
points and natural scalars, converts the points into Montgomery form, runs that kernel, and converts
the result back; `msmMont_eq_msm` is its equality with the naive sum.

The kernel takes scalars of 256 bits as four 64-bit limbs, so each scalar is reduced modulo the
order of the group (`Vesta.card_eq`) and split into limbs once, before the sum. A scalar that is
already below the order is left as it is.

On no terms the kernel would still sweep the `2 ^ c − 1` empty buckets of every window, so `msmMont`
returns the identity without running it.

It is for compiled code. Under `#eval` and `#guard` the limbs run in the interpreter, which is slow;
there, use the `ZMod` MSM `MsmProj.pippengerProjScatter`, which is the same sum.

The `Fast` interfaces are provisional: they are not guaranteed to remain public, and
may be folded into the existing API or otherwise changed incompatibly.
-/

namespace CompElliptic.Curves.Pasta.Fast.MsmMont

open Montgomery.Native64x4
open CompElliptic.Curves.Pasta.Fast.Projective
open CompElliptic.Curves.Pasta.Fast.Projective.PVes
open CompElliptic.Curves.Pasta.Fast.ProjectiveMont
open CompElliptic.Fields.Pasta (PALLAS_BASE_CARD)

/-! ## Conversions -/

/-- Enter Montgomery form, coordinatewise. -/
def ofPVes (P : PVes) : PM :=
  ⟨VestaFq.ofNat P.X.val, VestaFq.ofNat P.Y.val, VestaFq.ofNat P.Z.val⟩

/-- Leave Montgomery form, coordinatewise. -/
def toPVes (p : PM) : PVes :=
  ⟨((VestaFq.toLimbs4 p.X).toNat : Fq), ((VestaFq.toLimbs4 p.Y).toNat : Fq),
    ((VestaFq.toLimbs4 p.Z).toNat : Fq)⟩

theorem RM_ofPVes (P : PVes) : RM (ofPVes P) P := by
  refine ⟨?_, ?_⟩
  · -- The projections first: `WF` unified through them would unfold the limb arithmetic.
    show WFP (ofPVes P)
    simp only [WFP, ofPVes]
    exact ⟨wf_ofNat (ZMod.val_lt _), wf_ofNat (ZMod.val_lt _), wf_ofNat (ZMod.val_lt _)⟩
  simp only [toPVesM, ofPVes, montVal_ofNat (ZMod.val_lt _), ZMod.natCast_zmod_val]

theorem toPVes_eq {p : PM} (h : WFP p) : toPVes p = toPVesM p := by
  simp only [toPVes, toPVesM, natCast_toLimbs4 h.1, natCast_toLimbs4 h.2.1, natCast_toLimbs4 h.2.2]

/-! ## The MSM -/

/-- **Vesta's windowed Pippenger MSM over Montgomery limbs**, from affine points and natural scalars
to an affine point; `c` is the window.  On no terms the kernel does not run. -/
def msmMont (c : ℕ) (terms : List (ℕ × G)) : G :=
  if terms.isEmpty then 0
  else toAffine (toPVes (PM.msm c
    (terms.map fun t => (Limbs4.ofNat (t.1 % PALLAS_BASE_CARD), ofPVes (ofAffine t.2)))))

private theorem card_nsmul (P : G) : PALLAS_BASE_CARD • P = 0 := by
  rw [← Vesta.card_eq]; exact card_nsmul_eq_zero'

/-- **The Montgomery MSM equals the naive MSM** (`c ≥ 1`). -/
theorem msmMont_eq_msm (c : ℕ) (hc : 0 < c) (terms : List (ℕ × G)) :
    msmMont c terms = (terms.map fun t => t.1 • t.2).sum := by
  rw [msmMont]
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h, List.map_nil, List.sum_nil]
  obtain ⟨hwf, heq⟩ := kernel.msm_eq_sum Vesta.curve hA hB hy0 htwo card_nsmul (by decide)
    (by decide) ofPVes RM_ofPVes c hc terms
  rw [msm_eq, toPVes_eq hwf]
  exact heq

end CompElliptic.Curves.Pasta.Fast.MsmMont
