/-
Copyright (c) 2026 CompElliptic Contributors. All rights reserved.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Gregor Mitscha-Baude
-/
import CompElliptic.Curves.Pasta.Fast.ProjectiveMontDefs
import CompElliptic.Curves.Pasta.Fast.ProjectiveMont.Core
import CompElliptic.Curves.Pasta.Fast.PastaFq
import CompPoly.Fields.Pasta.Fast
import CompElliptic.Curves.Pasta.Fast.MsmProj

/-!
# The Montgomery kernel is the proven projective arithmetic

`CompElliptic.Curves.Pasta.Fast.ProjectiveMontDefs` has the projective Vesta arithmetic on
four-limb Montgomery residues; this module proves that it computes the
statement-surface functions of `Projective.lean` / `MsmProj.lean`.  There are two tiers, not
three: the bridge is the coordinatewise `montVal`, which is CompPoly's ring isomorphism
`FastField.toField` read off raw limbs, correct on well-formed residues (`WF`).

`toPVesM_padd` is the one commuting square of substance — the 33 field operations of the
addition pushed through the ring homomorphism, and the coordinates they compute identified with the
Renes–Costello–Batina closed forms by `ring`.  It stays here with
what else depends on the Vesta definitions: the closure of well-formedness under the addition, the
coefficients, the identity and the negation.  These make the Vesta definitions a `Core.Kernel`
(`kernel`), and the rest is an instance of the generic proof in `ProjectiveMont/Core.lean`: the
per-operation field lemmas, and the schedules, which mirror `MsmProj`'s and transport along
`RM p P := WFP p ∧ toPVesM p = P`.

## Main results

* `toPVesM_padd`, `toPVesM_pid`, `toPVesM_pneg` — addition, identity and negation
* `pnsmulM_spec` — the 256-step ladder is `n • ·` in the affine group, for `n < 2 ^ 256`
* `msmM_spec` — the windowed Pippenger MSM is `Fast.Msm.pippenger` at the scalars' values

`RM`, `RM2`, `RA` and the fold combinators (`foldl_rel₂`, `foldr_rel₂`, in
`ProjectiveMont/Core.lean`) are public rather than private: lifting a *further* shared schedule to
the Montgomery tier needs the same inductions.

The `Fast` interfaces are provisional: they are not guaranteed to remain public, and
may be folded into the existing API or otherwise changed incompatibly.
-/

namespace CompElliptic.Curves.Pasta.Fast.ProjectiveMont

open Montgomery.Native64x4
open CompElliptic.Curves.Pasta.Fast
open CompElliptic.Curves.Pasta.Fast.Projective
open CompElliptic.Curves.Pasta.Fast.Projective.PVes
open CompElliptic.Fields.Pasta (PALLAS_SCALAR_CARD)

/-- The Vesta base field, the ambient field of the projective statement surface. -/
local notation "Fq" => CompElliptic.Curves.Pasta.Fast.Projective.Fq

/-! ## The field level

Every `VestaFq` entry point is CompPoly's operation by definition (`Mont.add_eq`, `sub_eq`,
`mul_eq`, and `square_eq` with `squareCached_eq_mul`), so the field tier is CompPoly's proofs after
those equalities. -/

/-- A well-formed Montgomery residue: limbs holding a value below `q`.  This is exactly the
carrier property of `Montgomery.Native64x4.FastField PALLAS_SCALAR_CARD`. -/
def WF (x : Limbs4) : Prop := x.toNat < PALLAS_SCALAR_CARD

/-- The field value of a Montgomery residue: the residue divided by the radix `R = 2 ^ 256`. -/
def montVal (x : Limbs4) : Fq := (x.toNat : Fq) * ((2 ^ 256 : ℕ) : Fq)⁻¹

/-- A well-formed residue, packaged as an element of the proven fast field. -/
private def toFF (x : Limbs4) (h : WF x) : FastField PALLAS_SCALAR_CARD := ⟨x, h⟩

theorem montVal_eq_toField {x : Limbs4} (h : WF x) :
    montVal x = FastField.toField (toFF x h) :=
  Core.montVal_eq_toField (m := PALLAS_SCALAR_CARD) h

-- The constants of `VestaFq` are those of CompPoly's instance.
example : VestaFq.modulusLimbs = _root_.Vesta.Fast.instMont64x4Field.modulusLimbs := rfl
example : VestaFq.rModModulus = _root_.Vesta.Fast.instMont64x4Field.rModModulus := rfl
example : VestaFq.r2ModModulus = _root_.Vesta.Fast.instMont64x4Field.r2ModModulus := rfl
example : VestaFq.negInv = _root_.Vesta.Fast.instMont64x4Field.montgomeryNegInv := rfl

/-! ### Per-operation cast lemmas -/

theorem wf_add {a b : Limbs4} (ha : WF a) (hb : WF b) : WF (VestaFq.add a b) := by
  rw [VestaFq.add, Mont.add_eq]
  exact Core.wf_add (m := PALLAS_SCALAR_CARD) ha hb

theorem montVal_add {a b : Limbs4} (ha : WF a) (hb : WF b) :
    montVal (VestaFq.add a b) = montVal a + montVal b := by
  rw [VestaFq.add, Mont.add_eq]
  exact Core.montVal_add (m := PALLAS_SCALAR_CARD) ha hb

theorem wf_sub {a b : Limbs4} (ha : WF a) (hb : WF b) : WF (VestaFq.sub a b) := by
  rw [VestaFq.sub, Mont.sub_eq]
  exact Core.wf_sub (m := PALLAS_SCALAR_CARD) ha hb

theorem montVal_sub {a b : Limbs4} (ha : WF a) (hb : WF b) :
    montVal (VestaFq.sub a b) = montVal a - montVal b := by
  rw [VestaFq.sub, Mont.sub_eq]
  exact Core.montVal_sub (m := PALLAS_SCALAR_CARD) ha hb

theorem wf_neg {a : Limbs4} (ha : WF a) : WF (VestaFq.neg a) := by
  rw [VestaFq.neg, VestaFq.sub, Mont.sub_eq]
  exact Core.wf_neg (m := PALLAS_SCALAR_CARD) ha

theorem montVal_neg {a : Limbs4} (ha : WF a) : montVal (VestaFq.neg a) = -montVal a := by
  rw [VestaFq.neg, VestaFq.sub, Mont.sub_eq]
  exact Core.montVal_neg (m := PALLAS_SCALAR_CARD) ha

theorem wf_mul {a b : Limbs4} (ha : WF a) (hb : WF b) : WF (VestaFq.mul a b) := by
  rw [VestaFq.mul, Mont.mul_eq]
  exact Core.wf_mul (m := PALLAS_SCALAR_CARD) ha hb

theorem montVal_mul {a b : Limbs4} (ha : WF a) (hb : WF b) :
    montVal (VestaFq.mul a b) = montVal a * montVal b := by
  rw [VestaFq.mul, Mont.mul_eq]
  exact Core.montVal_mul (m := PALLAS_SCALAR_CARD) ha hb

theorem wf_square {a : Limbs4} (ha : WF a) : WF (VestaFq.square a) := by
  rw [VestaFq.square, Mont.square_eq, squareCached_eq_mul]
  exact Core.wf_mul (m := PALLAS_SCALAR_CARD) ha ha

theorem montVal_square {a : Limbs4} (ha : WF a) :
    montVal (VestaFq.square a) = montVal a * montVal a := by
  rw [VestaFq.square, Mont.square_eq, squareCached_eq_mul]
  exact Core.montVal_mul (m := PALLAS_SCALAR_CARD) ha ha

theorem wf_zero : WF VestaFq.zero := Core.wf_zero (m := PALLAS_SCALAR_CARD)

theorem montVal_zero : montVal VestaFq.zero = 0 := Core.montVal_zero (m := PALLAS_SCALAR_CARD)

theorem wf_one : WF VestaFq.one := Core.wf_one (m := PALLAS_SCALAR_CARD)

theorem montVal_one : montVal VestaFq.one = 1 := Core.montVal_one (m := PALLAS_SCALAR_CARD)

/-- **Entering Montgomery form is the canonical cast**, for canonical naturals.  This is
`FastField.ofCanonicalNat`'s correctness read off raw limbs. -/
theorem wf_ofNat {k : ℕ} (h : k < PALLAS_SCALAR_CARD) : WF (VestaFq.ofNat k) := by
  rw [VestaFq.ofNat, VestaFq.mul, Mont.mul_eq]
  exact Core.wf_ofNat (m := PALLAS_SCALAR_CARD) h

theorem montVal_ofNat {k : ℕ} (h : k < PALLAS_SCALAR_CARD) :
    montVal (VestaFq.ofNat k) = (k : Fq) := by
  rw [VestaFq.ofNat, VestaFq.mul, Mont.mul_eq]
  exact Core.montVal_ofNat (m := PALLAS_SCALAR_CARD) h

/-- **Leaving Montgomery form reads off the field value**: the cast of the canonical limbs. -/
theorem natCast_toLimbs4 {x : Limbs4} (h : WF x) :
    ((VestaFq.toLimbs4 x).toNat : Fq) = montVal x := by
  rw [VestaFq.toLimbs4, VestaFq.mul, Mont.mul_eq]
  exact Core.natCast_toLimbs4 (m := PALLAS_SCALAR_CARD) h

/-! ### The RCB coefficients -/

theorem wf_c15 : WF PM.c15 := wf_ofNat (by decide)

theorem montVal_c15 : montVal PM.c15 = 15 := by
  rw [show PM.c15 = VestaFq.ofNat 15 from rfl, montVal_ofNat (by decide)]; norm_num

/-! ## The point level -/

/-- Coordinatewise interpretation of a Montgomery triple as a projective point over `𝔽_q`. -/
def toPVesM (p : PM) : PVes := ⟨montVal p.X, montVal p.Y, montVal p.Z⟩

/-- All three coordinates are well-formed Montgomery residues. -/
def WFP (p : PM) : Prop := WF p.X ∧ WF p.Y ∧ WF p.Z

/-- The affine reading of a Montgomery triple. -/
def toGM (p : PM) : G := toAffine (toPVesM p)

@[simp] theorem toPVesM_X (p : PM) : (toPVesM p).X = montVal p.X := rfl
@[simp] theorem toPVesM_Y (p : PM) : (toPVesM p).Y = montVal p.Y := rfl
@[simp] theorem toPVesM_Z (p : PM) : (toPVesM p).Z = montVal p.Z := rfl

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
theorem toPVesM_padd {p r : PM} (hp : WFP p) (hr : WFP r) :
    toPVesM (PM.padd p r) = PVes.padd (toPVesM p) (toPVesM r) := by
  obtain ⟨hpx, hpy, hpz⟩ := hp
  obtain ⟨hrx, hry, hrz⟩ := hr
  -- By `rw`, as in `wfp_pneg`.
  rw [PM.padd]
  simp only [toPVesM, PVes.padd, Core.PPoint.padd, Core.PPoint.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp (maxDischargeDepth := 16) only [montVal_add, montVal_sub, montVal_mul, montVal_c15,
      wf_add, wf_sub, wf_mul, wf_c15,
      hpx, hpy, hpz, hrx, hry, hrz] <;>
    ring

@[simp] theorem toPVesM_pid : toPVesM PM.pid = PVes.pid := by
  simp only [toPVesM, PM.pid, PVes.pid, Core.PPoint.pid, Core.PPoint.mk.injEq]
  exact ⟨montVal_zero, montVal_one, montVal_zero⟩

/-- **The kernel's negation is coordinate negation of `Y`**, the short-Weierstrass inverse. -/
theorem toPVesM_pneg {p : PM} (h : WFP p) :
    toPVesM (PM.pneg p) = ⟨(toPVesM p).X, -(toPVesM p).Y, (toPVesM p).Z⟩ := by
  have hy : montVal (VestaFq.sub VestaFq.zero p.Y) = -montVal p.Y := by
    rw [montVal_sub wf_zero h.2.1, montVal_zero, zero_sub]
  -- By `rw`, as in `wfp_pneg`.
  rw [PM.pneg]
  simp only [toPVesM, hy]

/-! ### The kernel

What follows is the generic schedule proof at this kernel, and the negation, which is not part of
it. -/

/-- The Vesta definitions as an instance of the generic point kernel. -/
abbrev kernel : Core.Kernel Fq where
  Pt := PM
  pid := PM.pid
  padd := PM.padd
  WFP := WFP
  toP := toPVesM
  wfp_pid := wfp_pid
  toP_pid := toPVesM_pid
  wfp_padd := wfp_padd
  toP_padd := toPVesM_padd

/-! ### The affine reading

`WV` bundles the two invariants every group schedule carries; under it the kernel's `padd` is the
affine group addition, which is all the ladder and the Horner recombination need. -/

/-- A well-formed Montgomery triple denoting a representable projective point. -/
def WV (p : PM) : Prop := WFP p ∧ Valid (toPVesM p)

theorem WV_pid : WV PM.pid := kernel.WV_pid

theorem WV_padd {p r : PM} (hp : WV p) (hr : WV r) : WV (PM.padd p r) :=
  kernel.WV_padd hy0 htwo hp hr

@[simp] theorem toGM_pid : toGM PM.pid = 0 := kernel.toG_pid _ hA hB

/-- **The kernel's addition is the affine group addition** on representable points. -/
theorem toGM_padd {p r : PM} (hp : WV p) (hr : WV r) :
    toGM (PM.padd p r) = toGM p + toGM r :=
  kernel.toG_padd _ hA hB hy0 htwo hp hr

/-! ## The correspondence with the projective statement surface

`RM p P` says a Montgomery triple is well formed and denotes the projective point `P`; every
shared schedule preserves it. -/

/-- The kernel correspondence: a well-formed Montgomery triple denoting a given projective
point. -/
def RM (p : PM) (P : PVes) : Prop := WFP p ∧ toPVesM p = P

/-- The correspondence on ladder/downsweep state pairs. -/
def RM2 (s : PM × PM) (s' : PVes × PVes) : Prop := RM s.1 s'.1 ∧ RM s.2 s'.2

theorem RM_self {p : PM} (h : WFP p) : RM p (toPVesM p) := ⟨h, rfl⟩

theorem RM_toG {p : PM} {P : PVes} (h : RM p P) : toGM p = toAffine P := kernel.RM_toG _ hA hB h

/-- A corresponding pair inherits representability from the projective side. -/
theorem RM_valid {p : PM} {P : PVes} (h : RM p P) (hv : Valid P) : WV p := kernel.RM_valid h hv

theorem RM_padd {p r : PM} {P Q : PVes} (hp : RM p P) (hr : RM r Q) :
    RM (PM.padd p r) (PVes.padd P Q) := kernel.RM_padd hp hr

theorem RM_pid : RM PM.pid PVes.pid := kernel.RM_pid

theorem RM_pneg {p : PM} {P : PVes} (h : RM p P) :
    RM (PM.pneg p) ⟨P.X, -P.Y, P.Z⟩ := by
  refine ⟨wfp_pneg h.1, ?_⟩
  rw [toPVesM_pneg h.1, h.2]

/-! ## The scalar ladder -/

/-- The runtime ladder is the generic one at this kernel. -/
private theorem pnsmul_eq (n : ℕ) (p : PM) : PM.pnsmul n p = kernel.pnsmul n p := rfl

/-- **The kernel ladder computes `n • ·`** in the affine group, for scalars below `2 ^ 256`
(all Pasta scalars).  Statement shape mirrors `PVes.pnsmulFast_spec`. -/
theorem pnsmulM_spec {p : PM} (hwf : WFP p) (hp : Valid (toPVesM p)) (n : ℕ) (hn : n < 2 ^ 256) :
    WFP (PM.pnsmul n p) ∧ Valid (toPVesM (PM.pnsmul n p)) ∧
      toAffine (toPVesM (PM.pnsmul n p)) = n • toAffine (toPVesM p) := by
  rw [pnsmul_eq]
  exact kernel.pnsmul_spec _ hA hB hy0 htwo hwf hp n hn

/-! ## Arrays of kernel points -/

/-- `Array.get!`/`set!` need a default on the `PVes` side as well as on `PM`'s; the projective
identity is the right one on both, so an out-of-range read stays a corresponding pair. -/
instance : Inhabited PVes := ⟨PVes.pid⟩

/-- The array-level correspondence: cellwise `RM`. -/
def RA (a : Array PM) (b : Array PVes) : Prop := List.Forall₂ RM a.toList b.toList

theorem RA.size {a : Array PM} {b : Array PVes} (h : RA a b) : a.size = b.size :=
  Core.Kernel.RA.size (K := kernel) h

theorem RA.get {a : Array PM} {b : Array PVes} (h : RA a b) (k : ℕ) : RM a[k]! b[k]! :=
  Core.Kernel.RA.get (K := kernel) RM_pid h k

theorem RA.set {a : Array PM} {b : Array PVes} (h : RA a b) (k : ℕ) {p : PM} {P : PVes}
    (hp : RM p P) : RA (a.set! k p) (b.set! k P) :=
  Core.Kernel.RA.set (K := kernel) h k hp

theorem RA.modify {a : Array PM} {b : Array PVes} (h : RA a b) (k : ℕ)
    {f : PM → PM} {g : PVes → PVes} (hfg : ∀ p P, RM p P → RM (f p) (g P)) :
    RA (a.modify k f) (b.modify k g) :=
  Core.Kernel.RA.modify (K := kernel) h k hfg

theorem RA.map_toG {a : Array PM} {b : Array PVes} (h : RA a b) :
    a.map toGM = b.map toAffine :=
  Core.Kernel.RA.map_eq (K := kernel) (fun _ _ hr => RM_toG hr) h

theorem RA_self {a : Array PM} (h : ∀ p ∈ a, WFP p) : RA a (a.map toPVesM) :=
  kernel.RA_self h

/-! ## The windowed Pippenger MSM -/

/-- The runtime MSM is the generic one at this kernel: its window tasks are `List.map`
(`Msm.parMap_eq_map`). -/
theorem msm_eq (c : ℕ) (terms : List (Limbs4 × PM)) : PM.msm c terms = kernel.msm c terms := by
  simp only [PM.msm, Msm.parMap_eq_map, ite_self]
  rfl

/-- **The kernel's windowed Pippenger MSM is the proven affine Pippenger** at the values of the
scalars.  Statement shape mirrors `MsmProj.pippengerProjScatter_eq`. -/
theorem msmM_spec (c : ℕ) (hc : 0 < c) (terms : List (Limbs4 × PM))
    (hwf : ∀ t ∈ terms, WFP t.2) (hv : ∀ t ∈ terms, Valid (toPVesM t.2)) :
    toAffine (toPVesM (PM.msm c terms))
      = Msm.pippenger c (terms.map fun t => (t.1.toNat, toAffine (toPVesM t.2))) := by
  rw [msm_eq]
  exact kernel.msm_spec _ hA hB hy0 htwo c hc terms hwf hv

end CompElliptic.Curves.Pasta.Fast.ProjectiveMont
