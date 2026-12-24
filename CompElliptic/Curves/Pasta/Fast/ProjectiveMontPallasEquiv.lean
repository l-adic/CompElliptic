/-
Copyright (c) 2026 CompElliptic Contributors. All rights reserved.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Gregor Mitscha-Baude
-/
import CompElliptic.Curves.Pasta.Fast.ProjectiveMontPallasDefs
import CompElliptic.Curves.Pasta.Fast.ProjectiveMont.Core
import CompElliptic.Curves.Pasta.Fast.PastaFq
import CompPoly.Fields.Pasta.Fast
import CompElliptic.Curves.Pasta.Fast.Projective

/-!
# The Pallas Montgomery kernel is the proven projective arithmetic

The Pallas counterpart of `CompElliptic.Curves.Pasta.Fast.ProjectiveMontEquiv`:
`CompElliptic.Curves.Pasta.Fast.ProjectiveMontPallasDefs` has the projective Pallas
arithmetic on four-limb Montgomery residues, and this module proves that it
computes the statement-surface functions of `Projective.lean` / `MsmProj/Core.lean`.

`toPPalM_padd` is the one step of substance — the field operations of the addition pushed through
`montVal`, and the coordinates they compute identified with the Renes–Costello–Batina closed forms
by `ring`. With it the Pallas definitions are a `ProjectiveMont.Core.Kernel` (`kernel`), and the
ladder and the MSM are instances of the generic proof in `ProjectiveMont/Core.lean`. The
correspondence that the generic proof transports along (`RM`, `RA`, `WV`, `toG`) is used as
`kernel.RM`, …, and is not named again here.

## Main results

* `toPPalM_padd`, `toPPalM_pid`, `toPPalM_pneg` — addition, identity and negation
* `pnsmulM_spec` — the 256-step ladder is `n • ·` in the affine group, for `n < 2 ^ 256`
* `msmM_spec` — the windowed Pippenger MSM is `Fast.Msm.pippenger` at the scalars' values

The `Fast` interfaces are provisional: they are not guaranteed to remain public, and
may be folded into the existing API or otherwise changed incompatibly.
-/

namespace CompElliptic.Curves.Pasta.Fast.ProjectiveMontPallas

open Montgomery.Native64x4
open CompElliptic.Curves.Pasta.Fast
open CompElliptic.Curves.Pasta.Fast.Projective
open CompElliptic.Curves.Pasta.Fast.Projective.Pallas
open CompElliptic.Fields.Pasta (PALLAS_BASE_CARD)

/-! ## The field level

Every `PallasFq` entry point equals the corresponding operation of `ProjectiveMont/Core.lean`
(`Mont.add_eq`, `sub_eq`, `mul_eq`, and `square_eq` with `squareCached_eq_mul`), so each lemma is an
instance of the generic one. -/

-- The constants of `PallasFq` are those of CompPoly's instance.
example : PallasFq.modulusLimbs = _root_.Pallas.Fast.instMont64x4Field.modulusLimbs := rfl
example : PallasFq.rModModulus = _root_.Pallas.Fast.instMont64x4Field.rModModulus := rfl
example : PallasFq.r2ModModulus = _root_.Pallas.Fast.instMont64x4Field.r2ModModulus := rfl
example : PallasFq.negInv = _root_.Pallas.Fast.instMont64x4Field.montgomeryNegInv := rfl

/-- A well-formed Montgomery residue: limbs holding a value below `p`. -/
abbrev WF : Limbs4 → Prop := ProjectiveMont.Core.WF PALLAS_BASE_CARD

/-- The field value of a Montgomery residue: the residue divided by the radix `R = 2 ^ 256`. -/
abbrev montVal : Limbs4 → Fp := ProjectiveMont.Core.montVal PALLAS_BASE_CARD

theorem wf_add {a b : Limbs4} (ha : WF a) (hb : WF b) : WF (PallasFq.add a b) := by
  rw [PallasFq.add, Mont.add_eq]
  exact ProjectiveMont.Core.wf_add (m := PALLAS_BASE_CARD) ha hb

theorem montVal_add {a b : Limbs4} (ha : WF a) (hb : WF b) :
    montVal (PallasFq.add a b) = montVal a + montVal b := by
  rw [PallasFq.add, Mont.add_eq]
  exact ProjectiveMont.Core.montVal_add (m := PALLAS_BASE_CARD) ha hb

theorem wf_sub {a b : Limbs4} (ha : WF a) (hb : WF b) : WF (PallasFq.sub a b) := by
  rw [PallasFq.sub, Mont.sub_eq]
  exact ProjectiveMont.Core.wf_sub (m := PALLAS_BASE_CARD) ha hb

theorem montVal_sub {a b : Limbs4} (ha : WF a) (hb : WF b) :
    montVal (PallasFq.sub a b) = montVal a - montVal b := by
  rw [PallasFq.sub, Mont.sub_eq]
  exact ProjectiveMont.Core.montVal_sub (m := PALLAS_BASE_CARD) ha hb

theorem wf_neg {a : Limbs4} (ha : WF a) : WF (PallasFq.neg a) := by
  rw [PallasFq.neg, PallasFq.sub, Mont.sub_eq]
  exact ProjectiveMont.Core.wf_neg (m := PALLAS_BASE_CARD) ha

theorem montVal_neg {a : Limbs4} (ha : WF a) : montVal (PallasFq.neg a) = -montVal a := by
  rw [PallasFq.neg, PallasFq.sub, Mont.sub_eq]
  exact ProjectiveMont.Core.montVal_neg (m := PALLAS_BASE_CARD) ha

theorem wf_mul {a b : Limbs4} (ha : WF a) (hb : WF b) : WF (PallasFq.mul a b) := by
  rw [PallasFq.mul, Mont.mul_eq]
  exact ProjectiveMont.Core.wf_mul (m := PALLAS_BASE_CARD) ha hb

theorem montVal_mul {a b : Limbs4} (ha : WF a) (hb : WF b) :
    montVal (PallasFq.mul a b) = montVal a * montVal b := by
  rw [PallasFq.mul, Mont.mul_eq]
  exact ProjectiveMont.Core.montVal_mul (m := PALLAS_BASE_CARD) ha hb

theorem wf_square {a : Limbs4} (ha : WF a) : WF (PallasFq.square a) := by
  rw [PallasFq.square, Mont.square_eq, squareCached_eq_mul]
  exact ProjectiveMont.Core.wf_mul (m := PALLAS_BASE_CARD) ha ha

theorem montVal_square {a : Limbs4} (ha : WF a) :
    montVal (PallasFq.square a) = montVal a * montVal a := by
  rw [PallasFq.square, Mont.square_eq, squareCached_eq_mul]
  exact ProjectiveMont.Core.montVal_mul (m := PALLAS_BASE_CARD) ha ha

theorem wf_zero : WF PallasFq.zero := ProjectiveMont.Core.wf_zero (m := PALLAS_BASE_CARD)

theorem montVal_zero : montVal PallasFq.zero = 0 :=
  ProjectiveMont.Core.montVal_zero (m := PALLAS_BASE_CARD)

theorem wf_one : WF PallasFq.one := ProjectiveMont.Core.wf_one (m := PALLAS_BASE_CARD)

theorem montVal_one : montVal PallasFq.one = 1 :=
  ProjectiveMont.Core.montVal_one (m := PALLAS_BASE_CARD)

/-- **Entering Montgomery form is the canonical cast**, for canonical naturals. -/
theorem wf_ofNat {k : ℕ} (h : k < PALLAS_BASE_CARD) : WF (PallasFq.ofNat k) := by
  rw [PallasFq.ofNat, PallasFq.mul, Mont.mul_eq]
  exact ProjectiveMont.Core.wf_ofNat (m := PALLAS_BASE_CARD) h

theorem montVal_ofNat {k : ℕ} (h : k < PALLAS_BASE_CARD) :
    montVal (PallasFq.ofNat k) = (k : Fp) := by
  rw [PallasFq.ofNat, PallasFq.mul, Mont.mul_eq]
  exact ProjectiveMont.Core.montVal_ofNat (m := PALLAS_BASE_CARD) h

/-- **Leaving Montgomery form reads off the field value**: the cast of the canonical limbs. -/
theorem natCast_toLimbs4 {x : Limbs4} (h : WF x) :
    ((PallasFq.toLimbs4 x).toNat : Fp) = montVal x := by
  rw [PallasFq.toLimbs4, PallasFq.mul, Mont.mul_eq]
  exact ProjectiveMont.Core.natCast_toLimbs4 (m := PALLAS_BASE_CARD) h

/-! ### The RCB coefficients -/

theorem wf_c15 : WF PM.c15 := wf_ofNat (by decide)

theorem montVal_c15 : montVal PM.c15 = 15 := by
  rw [show PM.c15 = PallasFq.ofNat 15 from rfl, montVal_ofNat (by decide)]; norm_num

/-! ## The point level -/

/-- Coordinatewise interpretation of a Montgomery triple as a projective point over `𝔽_p`. -/
def toPPalM (p : PM) : PPal := ⟨montVal p.X, montVal p.Y, montVal p.Z⟩

/-- All three coordinates are well-formed Montgomery residues. -/
def WFP (p : PM) : Prop := WF p.X ∧ WF p.Y ∧ WF p.Z

theorem wfp_pid : WFP PM.pid := ⟨wf_zero, wf_one, wf_zero⟩

theorem wfp_pneg {p : PM} (h : WFP p) : WFP (PM.pneg p) := by
  -- The projections first: `WF` unified through them would unfold the limb arithmetic. By `rw`,
  -- not `simp`: the kernel would check `simp`'s unfolding by unfolding the field operations.
  rw [WFP, PM.pneg]
  exact ⟨h.1, wf_sub wf_zero h.2.1, h.2.2⟩

set_option maxRecDepth 8000 in
/-- **Well-formedness is closed under the kernel's RCB addition.**  Every node of the
coordinate expressions is a `mul`, an `add` or a `sub`, each of which ships its own
carrier proof.  The closure search runs `with_reducible`, so a candidate rule is rejected on
the head symbol instead of unfolding the CIOS rounds underneath it. -/
theorem wfp_padd {p r : PM} (hp : WFP p) (hr : WFP r) : WFP (PM.padd p r) := by
  obtain ⟨hpx, hpy, hpz⟩ := hp
  obtain ⟨hrx, hry, hrz⟩ := hr
  refine ⟨?_, ?_, ?_⟩ <;>
  · -- By `rw`, as in `wfp_pneg`.
    rw [PM.padd]
    dsimp only
    repeat' first
      | (with_reducible assumption)
      | (with_reducible exact wf_c15)
      | (with_reducible apply wf_mul)
      | (with_reducible apply wf_add)
      | (with_reducible apply wf_sub)

set_option maxRecDepth 8000 in
/-- **The kernel's addition is the projective addition.**  The three coordinates of the
Renes–Costello–Batina closed forms, computed from shared products on Montgomery residues with
CompPoly's field operations. -/
theorem toPPalM_padd {p r : PM} (hp : WFP p) (hr : WFP r) :
    toPPalM (PM.padd p r) = Pallas.padd (toPPalM p) (toPPalM r) := by
  obtain ⟨hpx, hpy, hpz⟩ := hp
  obtain ⟨hrx, hry, hrz⟩ := hr
  -- By `rw`, as in `wfp_pneg`.
  rw [PM.padd]
  simp only [toPPalM, Pallas.padd, Core.PPoint.padd, Core.PPoint.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp (maxDischargeDepth := 16) only [montVal_add, montVal_sub, montVal_mul, montVal_c15,
      wf_add, wf_sub, wf_mul, wf_c15,
      hpx, hpy, hpz, hrx, hry, hrz] <;>
    ring

@[simp] theorem toPPalM_pid : toPPalM PM.pid = Pallas.pid := by
  simp only [toPPalM, PM.pid, Pallas.pid, Core.PPoint.pid, Core.PPoint.mk.injEq]
  exact ⟨montVal_zero, montVal_one, montVal_zero⟩

/-- **The kernel's negation is coordinate negation of `Y`**, the short-Weierstrass inverse. -/
theorem toPPalM_pneg {p : PM} (h : WFP p) :
    toPPalM (PM.pneg p) = ⟨(toPPalM p).X, -(toPPalM p).Y, (toPPalM p).Z⟩ := by
  have hy : montVal (PallasFq.sub PallasFq.zero p.Y) = -montVal p.Y := by
    rw [montVal_sub wf_zero h.2.1, montVal_zero, zero_sub]
  -- By `rw`, as in `wfp_pneg`.
  rw [PM.pneg]
  simp only [toPPalM, hy]

/-! ## The kernel -/

/-- The Pallas definitions as an instance of the generic point kernel. -/
abbrev kernel : ProjectiveMont.Core.Kernel Fp where
  Pt := PM
  pid := PM.pid
  padd := PM.padd
  WFP := WFP
  toP := toPPalM
  wfp_pid := wfp_pid
  toP_pid := toPPalM_pid
  wfp_padd := wfp_padd
  toP_padd := toPPalM_padd

/-! ## The scalar ladder -/

/-- The runtime ladder is the generic one at this kernel. -/
private theorem pnsmul_eq (n : ℕ) (p : PM) : PM.pnsmul n p = kernel.pnsmul n p := rfl

/-- **The kernel ladder computes `n • ·`** in the affine group, for scalars below `2 ^ 256`
(all Pasta scalars).  Statement shape mirrors `Pallas.pnsmulFast_spec`. -/
theorem pnsmulM_spec {p : PM} (hwf : WFP p) (hp : Valid (toPPalM p)) (n : ℕ) (hn : n < 2 ^ 256) :
    WFP (PM.pnsmul n p) ∧ Valid (toPPalM (PM.pnsmul n p)) ∧
      toAffine (toPPalM (PM.pnsmul n p)) = n • toAffine (toPPalM p) := by
  rw [pnsmul_eq]
  exact kernel.pnsmul_spec _ hA hB hy0 htwo hwf hp n hn

/-! ## The windowed Pippenger MSM -/

/-- The runtime MSM is the generic one at this kernel: its window tasks are `List.map`
(`Msm.parMap_eq_map`). -/
theorem msm_eq (c : ℕ) (terms : List (Limbs4 × PM)) : PM.msm c terms = kernel.msm c terms := by
  simp only [PM.msm, Msm.parMap_eq_map, ite_self]
  rfl

/-- **The kernel's windowed Pippenger MSM is the proven affine Pippenger** at the values of the
scalars.  Statement shape mirrors `MsmProjPallas.pippengerProjScatter_eq`. -/
theorem msmM_spec (c : ℕ) (hc : 0 < c) (terms : List (Limbs4 × PM))
    (hwf : ∀ t ∈ terms, WFP t.2) (hv : ∀ t ∈ terms, Valid (toPPalM t.2)) :
    toAffine (toPPalM (PM.msm c terms))
      = Msm.pippenger c (terms.map fun t => (t.1.toNat, toAffine (toPPalM t.2))) := by
  rw [msm_eq]
  exact kernel.msm_spec _ hA hB hy0 htwo c hc terms hwf hv

end CompElliptic.Curves.Pasta.Fast.ProjectiveMontPallas
