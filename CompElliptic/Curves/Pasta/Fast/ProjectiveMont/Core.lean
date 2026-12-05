/-
Copyright (c) 2026 CompElliptic Contributors. All rights reserved.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Gregor Mitscha-Baude
-/
import CompPoly.Fields.Montgomery.Native64x4Field
import CompElliptic.Curves.Pasta.Fast.MsmProj.Core
import CompElliptic.Curves.Pasta.Fast.ProjectiveMont.Digit

/-!
# The Montgomery kernel correspondence, generic over the base field

The proof that a projective point kernel over four-limb Montgomery residues computes the projective
arithmetic of `Projective/Core.lean` and the Pippenger MSM of `MsmProj/Core.lean`, for any curve
`y² = x³ + 5` without 2-torsion over a field with `2 ≠ 0` (the hypotheses `hy0` and `htwo` of those
two modules). Each Pasta curve instantiates it (Vesta in `ProjectiveMontEquiv.lean`, Pallas in
`ProjectiveMontPallasEquiv.lean`). There are three generic layers.

* **Field.** For any `Mont64x4Field m`, the limb operations compute the operations of `ZMod m` under
  `montVal` on well-formed residues (`WF`). This is CompPoly's `FastField.toField`, read off raw
  limbs. A curve's monomorphic entry points (`VestaFq.add`, `PallasFq.add`, …) equal these
  operations (`Branchless.add_eq`, `sub_eq`, `mul_eq`), so each curve states its field lemmas as
  instances.
* **Digits.** The MSM takes its scalars as four 64-bit limbs and reads the digit of a window off
  them (`digit`, in `ProjectiveMont/Digit.lean`); by `digit_eq` it is the base-`2 ^ c` digit of the
  scalar's value, `Msm.digit`.
* **Schedules.** `Kernel F` is a type of points with an identity and an addition that read as those
  of `PPoint F`. The ladder, the bucket scatter, the window value, the Horner recombination and the
  MSM are defined over any kernel, and transport along `RM p P := WFP p ∧ toP p = P` (and, where the
  group law is needed, along `toG`).

What is left to a curve is the one step that depends on its own definitions, that its transcription
of the Renes–Costello–Batina formulas is a kernel, and the facts of the curve: `hy0`, `htwo` and,
for `Kernel.msm_eq_sum`, an exponent of its group.

## Main results

* `digit_eq` — the digit of window `i` at width `c` of limbs `w` is `w.toNat / (2 ^ c) ^ i % 2 ^ c`
* `Kernel.pnsmul_spec` — the 256-step ladder is `n • ·` in the affine group, for `n < 2 ^ 256`
* `Kernel.msm_spec` — the windowed Pippenger MSM is `Fast.Msm.pippenger` at the scalars' values
* `Kernel.msm_eq_sum` — from affine points and arbitrary natural scalars, it is the naive sum

The `Fast` interfaces are provisional: they are not guaranteed to remain public, and may be folded
into the existing API or otherwise changed incompatibly.
-/

namespace CompElliptic.Curves.Pasta.Fast.ProjectiveMont

/-! ## Relation-preserving folds -/

/-- A relation-preserving `foldl` whose step may use a property of the list elements. -/
theorem foldl_rel₂ {σ σ' β : Type} (R : σ → σ' → Prop) (P : β → Prop) :
    ∀ (l : List β) (f : σ → β → σ) (g : σ' → β → σ'),
      (∀ s s' x, P x → R s s' → R (f s x) (g s' x)) → (∀ x ∈ l, P x) →
      ∀ s s', R s s' → R (l.foldl f s) (l.foldl g s') := by
  intro l
  induction l with
  | nil => intro _ _ _ _ s s' h; exact h
  | cons x l ih =>
    intro f g hstep hP s s' h
    exact ih f g hstep (fun y hy => hP y (by simp [hy])) _ _
      (hstep s s' x (hP x (by simp)) h)

/-- A relation-preserving `foldr` whose step may use a property of the list elements. -/
theorem foldr_rel₂ {σ σ' β : Type} (R : σ → σ' → Prop) (P : β → Prop) :
    ∀ (l : List β) (f : β → σ → σ) (g : β → σ' → σ'),
      (∀ x s s', P x → R s s' → R (f x s) (g x s')) → (∀ x ∈ l, P x) →
      ∀ s s', R s s' → R (l.foldr f s) (l.foldr g s') := by
  intro l
  induction l with
  | nil => intro _ _ _ _ s s' h; exact h
  | cons x l ih =>
    intro f g hstep hP s s' h
    exact hstep x _ _ (hP x (by simp))
      (ih f g hstep (fun y hy => hP y (by simp [hy])) s s' h)

namespace Core

open Montgomery.Native64x4
open CompElliptic.CurveForms.ShortWeierstrass
open CompElliptic.Curves.Pasta.Fast.Projective.Core (PPoint)
open CompElliptic.Curves.Pasta.Fast.Projective.Core.PPoint

/-! ## The field level -/

section Field

variable {m : ℕ}

/-- A well-formed Montgomery residue: limbs holding a value below `m`.  This is exactly the
carrier property of `Montgomery.Native64x4.FastField m`. -/
def WF (m : ℕ) (x : Limbs4) : Prop := x.toNat < m

/-- The field value of a Montgomery residue: the residue divided by the radix `R = 2 ^ 256`. -/
def montVal (m : ℕ) (x : Limbs4) : ZMod m := (x.toNat : ZMod m) * ((2 ^ 256 : ℕ) : ZMod m)⁻¹

variable [P : Mont64x4Field m]

/-- A well-formed residue, packaged as an element of the proven fast field. -/
private def toFF (x : Limbs4) (h : WF m x) : FastField m := ⟨x, h⟩

/-- `WF` in the form of CompPoly's limb lemmas, as a bound by the modulus limbs. The closures of
`add`, `sub`, `neg`, `mul` and `ofNat` go through it: read off `FastField`'s operations, the unifier
would unfold their carry chains. -/
private theorem wf_iff {x : Limbs4} : WF m x ↔ x.toNat < P.modulusLimbs.toNat := by
  rw [Mont64x4Field.q_toNat]
  rfl

theorem montVal_eq_toField {x : Limbs4} (h : WF m x) :
    montVal m x = FastField.toField (toFF x h) := by
  have hmod := (mul_spec _ _ x Limbs4.one Mont64x4Field.negInv_mul_q (wf_iff.1 h)).2
  rw [Mont64x4Field.q_toNat, Limbs4.one_toNat, Nat.mul_one] at hmod
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod
  rw [Nat.cast_mul] at hcast
  rw [montVal, ← hcast, mul_comm ((2 ^ 256 : ℕ) : ZMod m), mul_assoc,
    mul_inv_cancel₀ Mont64x4Field.r_ne_zero, mul_one]
  rfl

/-! ### Per-operation cast lemmas -/

theorem wf_add {a b : Limbs4} (ha : WF m a) (hb : WF m b) :
    WF m (Montgomery.Native64x4.add P.modulusLimbs a b) :=
  wf_iff.2 (add_lt _ _ _ (wf_iff.1 ha) (wf_iff.1 hb))

theorem montVal_add {a b : Limbs4} (ha : WF m a) (hb : WF m b) :
    montVal m (Montgomery.Native64x4.add P.modulusLimbs a b) = montVal m a + montVal m b := by
  rw [montVal_eq_toField (wf_add ha hb), montVal_eq_toField ha, montVal_eq_toField hb]
  exact FastField.toField_add (toFF a ha) (toFF b hb)

theorem wf_sub {a b : Limbs4} (ha : WF m a) (hb : WF m b) :
    WF m (Montgomery.Native64x4.sub P.modulusLimbs a b) :=
  wf_iff.2 (sub_lt _ _ _ (wf_iff.1 ha) (wf_iff.1 hb))

theorem montVal_sub {a b : Limbs4} (ha : WF m a) (hb : WF m b) :
    montVal m (Montgomery.Native64x4.sub P.modulusLimbs a b) = montVal m a - montVal m b := by
  rw [montVal_eq_toField (wf_sub ha hb), montVal_eq_toField ha, montVal_eq_toField hb]
  exact FastField.toField_sub (toFF a ha) (toFF b hb)

theorem wf_neg {a : Limbs4} (ha : WF m a) :
    WF m (Montgomery.Native64x4.neg P.modulusLimbs a) :=
  wf_iff.2 (neg_lt _ _ (wf_iff.1 ha))

theorem montVal_neg {a : Limbs4} (ha : WF m a) :
    montVal m (Montgomery.Native64x4.neg P.modulusLimbs a) = -montVal m a := by
  rw [montVal_eq_toField (wf_neg ha), montVal_eq_toField ha]
  exact FastField.toField_neg (toFF a ha)

theorem wf_mul {a b : Limbs4} (ha : WF m a) (_hb : WF m b) :
    WF m (Montgomery.Native64x4.mul P.modulusLimbs P.montgomeryNegInv a b) :=
  wf_iff.2 (mul_spec _ _ a b Mont64x4Field.negInv_mul_q (wf_iff.1 ha)).1

theorem montVal_mul {a b : Limbs4} (ha : WF m a) (hb : WF m b) :
    montVal m (Montgomery.Native64x4.mul P.modulusLimbs P.montgomeryNegInv a b)
      = montVal m a * montVal m b := by
  rw [montVal_eq_toField (wf_mul ha hb), montVal_eq_toField ha, montVal_eq_toField hb]
  exact FastField.toField_mul (toFF a ha) (toFF b hb)

theorem wf_zero : WF m Limbs4.zero := (FastField.zero m).property

theorem montVal_zero : montVal m Limbs4.zero = 0 := by
  rw [montVal_eq_toField wf_zero]
  exact FastField.toField_zero

theorem wf_one : WF m P.rModModulus := (FastField.one m).property

theorem montVal_one : montVal m P.rModModulus = 1 := by
  rw [montVal_eq_toField wf_one]
  exact FastField.toField_one

/-! ### Entering and leaving Montgomery form -/

/-- **Entering Montgomery form is the canonical cast**, for canonical naturals.  This is
`FastField.ofCanonicalNat`'s correctness read off raw limbs. -/
theorem wf_ofNat {k : ℕ} (h : k < m) :
    WF m (Montgomery.Native64x4.mul P.modulusLimbs P.montgomeryNegInv (Limbs4.ofNat k)
      P.r2ModModulus) :=
  wf_iff.2 (mul_spec _ _ _ _ Mont64x4Field.negInv_mul_q (by
    rw [Limbs4.ofNat_toNat, Mont64x4Field.q_toNat,
      Nat.mod_eq_of_lt (h.trans Mont64x4Field.modulus_lt)]
    exact h)).1

theorem montVal_ofNat {k : ℕ} (h : k < m) :
    montVal m (Montgomery.Native64x4.mul P.modulusLimbs P.montgomeryNegInv (Limbs4.ofNat k)
      P.r2ModModulus) = (k : ZMod m) := by
  rw [montVal_eq_toField (wf_ofNat h)]
  exact FastField.toField_ofCanonicalNat h

/-- **Leaving Montgomery form reads off the field value**: the cast of the canonical limbs. -/
theorem natCast_toLimbs4 {x : Limbs4} (h : WF m x) :
    ((Montgomery.Native64x4.mul P.modulusLimbs P.montgomeryNegInv x Limbs4.one).toNat : ZMod m)
      = montVal m x :=
  (montVal_eq_toField h).symm

end Field

/-! ## Window digits of four-limb scalars -/

private theorem toNat_wordAt (w : Limbs4) (q : UInt64) :
    (wordAt w q).toNat = w.toNat / 2 ^ (32 * q.toNat) % 2 ^ 64 := by
  have h0 := UInt64.toNat_lt w.l0
  have h1 := UInt64.toNat_lt w.l1
  have h2 := UInt64.toNat_lt w.l2
  have h3 := UInt64.toNat_lt w.l3
  unfold wordAt
  split
  rotate_left 8
  · simp only [← UInt64.toNat_inj, UInt64.reduceToNat, imp_false] at *
    have hlt : w.toNat < 2 ^ (32 * q.toNat) :=
      (Limbs4.toNat_lt w).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
  all_goals
    simp only [Limbs4.toNat, UInt64.toNat_add, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
      UInt64.reduceToNat, Nat.reduceMod, Nat.reduceMul, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega

/-- Bits `[r, r + c)` of `a % 2 ^ 64` are those of `a`, for `r + c ≤ 64`. -/
private theorem mod_two_pow_div_mod {a r c : ℕ} (h : r + c ≤ 64) :
    a % 2 ^ 64 / 2 ^ r % 2 ^ c = a / 2 ^ r % 2 ^ c := by
  rw [show 64 = r + (64 - r) by omega, Nat.pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

/-- **The digit read off the limbs** is the base-`2 ^ c` digit of their value, for every width. -/
theorem digit_eq (c i : ℕ) (w : Limbs4) : digit c i w = w.toNat / (2 ^ c) ^ i % 2 ^ c := by
  unfold digit
  split
  · rename_i h
    obtain ⟨hc, hi⟩ := h
    have hci : c * i < 2 ^ 64 := by
      have := Nat.mul_le_mul hc hi.le
      omega
    have hs : (c.toUInt64 * i.toUInt64).toNat = c * i := by
      rw [UInt64.toNat_mul, Nat.toUInt64_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat',
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hci]
    have hmask : ((1 : UInt64) <<< c.toUInt64 - 1).toNat = 2 ^ c - 1 := by
      have h1 : ((1 : UInt64) <<< c.toUInt64).toNat = 2 ^ c := by
        simp only [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', UInt64.reduceToNat]
        rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c < 64),
          Nat.shiftLeft_eq, Nat.one_mul,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; exact Nat.one_le_two_pow),
        h1]
      rfl
    have hand : c * i &&& 31 = c * i % 32 := Nat.and_two_pow_sub_one_eq_mod _ 5
    simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, hmask, Nat.and_two_pow_sub_one_eq_mod,
      toNat_wordAt, hs, UInt64.reduceToNat, Nat.reduceMod, hand, Nat.shiftRight_eq_div_pow]
    rw [show (2 : ℕ) ^ 5 = 32 from rfl, Nat.mod_eq_of_lt (by omega : c * i % 32 < 64),
      mod_two_pow_div_mod (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.div_add_mod,
      ← Nat.pow_mul]
  · rfl

/-! ## Point kernels -/

/-- A point kernel over the field `F`: a type of points with an identity and an addition, which on
well-formed points read as the identity and the Renes–Costello–Batina addition of `PPoint F`. -/
structure Kernel (F : Type) [Field F] where
  /-- The points of the kernel. -/
  Pt : Type
  /-- The identity. -/
  pid : Pt
  /-- The addition. -/
  padd : Pt → Pt → Pt
  /-- The points whose reading is meaningful. -/
  WFP : Pt → Prop
  /-- The projective point that a kernel point denotes. -/
  toP : Pt → PPoint F
  wfp_pid : WFP pid
  toP_pid : toP pid = PPoint.pid
  wfp_padd : ∀ {p r : Pt}, WFP p → WFP r → WFP (padd p r)
  toP_padd : ∀ {p r : Pt}, WFP p → WFP r → toP (padd p r) = PPoint.padd (toP p) (toP r)

namespace Kernel

variable {F : Type} [Field F] (K : Kernel F)

/-! ### Schedules

The schedules of the runtime kernels (`PM.pnsmul`, …, `PM.msm` in `ProjectiveMontDefs.lean` and
`ProjectiveMontPallasDefs.lean`), over any kernel. Each runtime schedule is the one here by `rfl`,
but for `PM.msm`, whose window values are tasks from 64 terms on: it is `msm` by
`Msm.parMap_eq_map`. -/

/-- Fixed 256-step LSB-first double-and-add ladder. -/
def pnsmul (n : ℕ) (p : K.Pt) : K.Pt :=
  (List.range 256).foldl
    (fun (st : K.Pt × K.Pt) i =>
      let acc := if (n >>> i) &&& 1 = 1 then K.padd st.1 st.2 else st.1
      (acc, K.padd st.2 st.2))
    (K.pid, p) |>.1

/-- One Array-scatter step (mirrors `MsmProj.Core.pscatterStep`). -/
def scatterStep (a : Array K.Pt) (p : ℕ × K.Pt) : Array K.Pt :=
  if p.1 = 0 then a else a.modify (p.1 - 1) (fun v => K.padd v p.2)

/-- Scatter a digit-tagged point list into its `base − 1` buckets in one pass. -/
def bucketScatter (base : ℕ) (dp : List (ℕ × K.Pt)) : Array K.Pt :=
  dp.foldl K.scatterStep (Array.replicate (base - 1) K.pid)

/-- One step of the bucket downsweep (mirrors `MsmProj.Core.paccStep`). -/
def accStep (a : K.Pt) (p : K.Pt × K.Pt) : K.Pt × K.Pt :=
  (K.padd p.1 a, K.padd p.2 (K.padd p.1 a))

/-- The window-`i` value at width `c`, from the digits `digit c i` of four-limb scalars (mirrors
`MsmProj.Core.pwindowValueFast` in base `2 ^ c`). -/
def windowValue (c i : ℕ) (terms : List (Limbs4 × K.Pt)) : K.Pt :=
  (List.foldr K.accStep (K.pid, K.pid)
    (K.bucketScatter (2 ^ c) (terms.map fun t => (digit c i t.1, t.2))).toList).2

/-- `c`-fold doubling — the `2 ^ c •` Horner step between adjacent windows. -/
def pdoublings (c : ℕ) (p : K.Pt) : K.Pt := (List.range c).foldl (fun a _ => K.padd a a) p

/-- Windowed Pippenger MSM over four-limb scalars, window `c` (mirrors
`MsmProj.Core.pippengerProjScatter`, with the window count fixed at `⌈256 / c⌉` and the `2 ^ c •`
step spelled as `c` doublings). -/
def msm (c : ℕ) (terms : List (Limbs4 × K.Pt)) : K.Pt :=
  let numWindows := (256 + c - 1) / c
  ((List.range numWindows).map fun i => K.windowValue c i terms).foldr
    (fun v acc => K.padd (K.pdoublings c acc) v) K.pid

/-! ### The correspondence with the projective statement surface

`RM p P` says a kernel point is well formed and denotes the projective point `P`; every shared
schedule preserves it. -/

/-- The kernel correspondence: a well-formed kernel point denoting a given projective point. -/
def RM (p : K.Pt) (P : PPoint F) : Prop := K.WFP p ∧ K.toP p = P

/-- The correspondence on ladder/downsweep state pairs. -/
def RM2 (s : K.Pt × K.Pt) (s' : PPoint F × PPoint F) : Prop := K.RM s.1 s'.1 ∧ K.RM s.2 s'.2

theorem RM_self {p : K.Pt} (h : K.WFP p) : K.RM p (K.toP p) := ⟨h, rfl⟩

theorem RM_padd {p r : K.Pt} {P Q : PPoint F} (hp : K.RM p P) (hr : K.RM r Q) :
    K.RM (K.padd p r) (PPoint.padd P Q) := by
  refine ⟨K.wfp_padd hp.1 hr.1, ?_⟩
  rw [K.toP_padd hp.1 hr.1, hp.2, hr.2]

theorem RM_pid : K.RM K.pid PPoint.pid := ⟨K.wfp_pid, K.toP_pid⟩

/-! ### Arrays of kernel points -/

section Arrays

private theorem forall₂_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      ∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), R l₁[i] l₂[i] := by
  intro l₁ l₂ h
  induction h with
  | nil => intro i h₁ _; simp at h₁
  | cons hab _ ih =>
    intro i h₁ h₂
    cases i with
    | zero => exact hab
    | succ k => exact ih k (by simpa using h₁) (by simpa using h₂)

private theorem forall₂_set {α β : Type} {R : α → β → Prop} {x : α} {y : β} (hxy : R x y) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      ∀ i, List.Forall₂ R (l₁.set i x) (l₂.set i y) := by
  intro l₁ l₂ h
  induction h with
  | nil => intro i; cases i <;> exact List.Forall₂.nil
  | cons hab hl ih =>
    intro i
    cases i with
    | zero => exact List.Forall₂.cons hxy hl
    | succ k => exact List.Forall₂.cons hab (ih k)

private theorem forall₂_modify {α β : Type} {R : α → β → Prop} {f : α → α} {g : β → β}
    (hfg : ∀ a b, R a b → R (f a) (g b)) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      ∀ i, List.Forall₂ R (l₁.modify i f) (l₂.modify i g) := by
  intro l₁ l₂ h
  induction h with
  | nil => intro i; cases i <;> exact List.Forall₂.nil
  | cons hab hl ih =>
    intro i
    cases i with
    | zero => exact List.Forall₂.cons (hfg _ _ hab) hl
    | succ k => exact List.Forall₂.cons hab (ih k)

private theorem forall₂_replicate {α β : Type} {R : α → β → Prop} {x : α} {y : β} (h : R x y) :
    ∀ n, List.Forall₂ R (List.replicate n x) (List.replicate n y)
  | 0 => List.Forall₂.nil
  | n + 1 => List.Forall₂.cons h (forall₂_replicate h n)

private theorem forall₂_map_eq {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    (hfg : ∀ a b, R a b → f a = g b) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → l₁.map f = l₂.map g := by
  intro l₁ l₂ h
  induction h with
  | nil => rfl
  | cons hab _ ih => rw [List.map_cons, List.map_cons, hfg _ _ hab, ih]

private theorem forall₂_map_self {α β : Type} {R : α → β → Prop} {P : α → Prop} {f : α → β}
    (hf : ∀ a, P a → R a (f a)) :
    ∀ (l : List α), (∀ a ∈ l, P a) → List.Forall₂ R l (l.map f)
  | [], _ => List.Forall₂.nil
  | a :: l, h =>
    List.Forall₂.cons (hf a (h a (by simp)))
      (forall₂_map_self hf l fun b hb => h b (by simp [hb]))

/-- The array-level correspondence: cellwise `RM`. -/
def RA (a : Array K.Pt) (b : Array (PPoint F)) : Prop := List.Forall₂ K.RM a.toList b.toList

variable {K}

theorem RA.size {a : Array K.Pt} {b : Array (PPoint F)} (h : K.RA a b) : a.size = b.size := by
  have := List.Forall₂.length_eq h
  rwa [Array.length_toList, Array.length_toList] at this

/-- An out-of-range read gives the two defaults, so these have to correspond. -/
theorem RA.get [Inhabited K.Pt] [Inhabited (PPoint F)] (hd : K.RM default default)
    {a : Array K.Pt} {b : Array (PPoint F)} (h : K.RA a b) (k : ℕ) : K.RM a[k]! b[k]! := by
  by_cases hk : k < a.size
  · have hk' : k < b.size := h.size ▸ hk
    rw [getElem!_pos a k hk, getElem!_pos b k hk']
    have := forall₂_getElem h k (by rwa [Array.length_toList]) (by rwa [Array.length_toList])
    rwa [Array.getElem_toList, Array.getElem_toList] at this
  · have hk' : ¬ k < b.size := by rw [← h.size]; exact hk
    rw [getElem!_neg a k hk, getElem!_neg b k hk']
    exact hd

theorem RA.set {a : Array K.Pt} {b : Array (PPoint F)} (h : K.RA a b) (k : ℕ) {p : K.Pt}
    {P : PPoint F} (hp : K.RM p P) : K.RA (a.set! k p) (b.set! k P) := by
  simp only [RA, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
  exact forall₂_set hp h k

theorem RA.modify {a : Array K.Pt} {b : Array (PPoint F)} (h : K.RA a b) (k : ℕ)
    {f : K.Pt → K.Pt} {g : PPoint F → PPoint F} (hfg : ∀ p P, K.RM p P → K.RM (f p) (g P)) :
    K.RA (a.modify k f) (b.modify k g) := by
  simp only [RA, Array.toList_modify]
  exact forall₂_modify hfg h k

/-- Corresponding arrays agree under any pair of readings that agrees on corresponding points. -/
theorem RA.map_eq {γ : Type} {f : K.Pt → γ} {g : PPoint F → γ}
    (hfg : ∀ p P, K.RM p P → f p = g P)
    {a : Array K.Pt} {b : Array (PPoint F)} (h : K.RA a b) : a.map f = b.map g := by
  have := forall₂_map_eq hfg h
  rw [← Array.toList_map, ← Array.toList_map] at this
  exact Array.toList_inj.mp this

variable (K)

theorem RA_self {a : Array K.Pt} (h : ∀ p ∈ a, K.WFP p) : K.RA a (a.map K.toP) := by
  simp only [RA, Array.toList_map]
  exact forall₂_map_self (P := K.WFP) (fun p hp => K.RM_self hp) a.toList
    (fun p hp => h p (by simpa using hp))

end Arrays

/-! ### Window values

Window values transport by `RM` onto `MsmProj.Core.pwindowValueFast` in base `2 ^ c`, at the values
of the scalars (`digit_eq`). -/

private theorem RA_scatterStep {a : Array K.Pt} {b : Array (PPoint F)} (h : K.RA a b)
    {t : ℕ × K.Pt} (ht : K.WFP t.2) :
    K.RA (K.scatterStep a t) (MsmProj.Core.pscatterStep b (t.1, K.toP t.2)) := by
  simp only [scatterStep, MsmProj.Core.pscatterStep]
  by_cases h0 : t.1 = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    exact h
  · rw [ite_eq_right h0, ite_eq_right h0]
    exact h.modify _ (fun _ _ hpn => K.RM_padd hpn (K.RM_self ht))

private theorem RA_bucketScatter (base : ℕ) (dp : List (ℕ × K.Pt)) (h : ∀ t ∈ dp, K.WFP t.2) :
    K.RA (K.bucketScatter base dp)
      (MsmProj.Core.pbucketScatter base (dp.map fun t => (t.1, K.toP t.2))) := by
  simp only [bucketScatter, MsmProj.Core.pbucketScatter, List.foldl_map]
  refine foldl_rel₂ K.RA (fun t : ℕ × K.Pt => K.WFP t.2) dp _ _
    (fun s s' x hx hs => K.RA_scatterStep (t := x) hs hx) h _ _ ?_
  simp only [RA, Array.toList_replicate]
  exact forall₂_replicate K.RM_pid _

private theorem RM2_foldr_accStep :
    ∀ {L : List K.Pt} {L' : List (PPoint F)}, List.Forall₂ K.RM L L' →
      K.RM2 (L.foldr K.accStep (K.pid, K.pid))
        (L'.foldr MsmProj.Core.paccStep (PPoint.pid, PPoint.pid)) := by
  intro L L' h
  induction h with
  | nil => exact ⟨K.RM_pid, K.RM_pid⟩
  | cons hab _ ih =>
    simp only [List.foldr_cons, accStep, MsmProj.Core.paccStep]
    exact ⟨K.RM_padd ih.1 hab, K.RM_padd ih.2 (K.RM_padd ih.1 hab)⟩

theorem RM_windowValue (c i : ℕ) (terms : List (Limbs4 × K.Pt)) (h : ∀ t ∈ terms, K.WFP t.2) :
    K.RM (K.windowValue c i terms)
      (MsmProj.Core.pwindowValueFast (2 ^ c) i (terms.map fun t => (t.1.toNat, K.toP t.2))) := by
  have hdp : ∀ t ∈ terms.map (fun t : Limbs4 × K.Pt => (digit c i t.1, t.2)), K.WFP t.2 := by
    intro t ht
    rw [List.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    exact h s hs
  have hb := K.RA_bucketScatter (2 ^ c)
    (terms.map fun t : Limbs4 × K.Pt => (digit c i t.1, t.2)) hdp
  have halign : (terms.map fun t : Limbs4 × K.Pt => (digit c i t.1, t.2)).map
        (fun t : ℕ × K.Pt => (t.1, K.toP t.2))
      = MsmProj.Core.pdpOf (2 ^ c) i
          (terms.map fun t : Limbs4 × K.Pt => (t.1.toNat, K.toP t.2)) := by
    simp only [MsmProj.Core.pdpOf, Msm.digit, List.map_map, Function.comp_def, digit_eq]
  rw [halign] at hb
  exact (K.RM2_foldr_accStep hb).2

/-! ### The affine reading

`WV` bundles the two invariants every group schedule carries; under it the kernel's `padd` is the
affine group addition, which is all the ladder and the Horner recombination need. -/

/-- A well-formed kernel point denoting a representable projective point. -/
def WV (p : K.Pt) : Prop := K.WFP p ∧ Valid (K.toP p)

/-- A corresponding pair inherits representability from the projective side. -/
theorem RM_valid {p : K.Pt} {P : PPoint F} (h : K.RM p P) (hv : Valid P) : K.WV p :=
  ⟨h.1, by rw [h.2]; exact hv⟩

theorem WV_pid : K.WV K.pid := K.RM_valid K.RM_pid valid_pid

variable [DecidableEq F] (E : SWCurve F) (hA : E.A = 0) (hB : E.B = 5)

/-- The affine reading of a kernel point. -/
def toG (p : K.Pt) : SWPoint E := PPoint.toAffine E hA hB (K.toP p)

theorem RM_toG {p : K.Pt} {P : PPoint F} (h : K.RM p P) :
    K.toG E hA hB p = PPoint.toAffine E hA hB P := by rw [toG, h.2]

theorem toG_pid : K.toG E hA hB K.pid = 0 := by rw [toG, K.toP_pid, toAffine_pid]

section Group

variable (hy0 : ∀ x : F, ¬ OnCurve 0 5 (x, 0)) (htwo : (2 : F) ≠ 0)

include hy0 htwo in
theorem WV_padd {p r : K.Pt} (hp : K.WV p) (hr : K.WV r) : K.WV (K.padd p r) :=
  K.RM_valid (K.RM_padd (K.RM_self hp.1) (K.RM_self hr.1)) (valid_padd hy0 htwo hp.2 hr.2)

include hy0 htwo in
/-- **The kernel's addition is the affine group addition** on representable points. -/
theorem toG_padd {p r : K.Pt} (hp : K.WV p) (hr : K.WV r) :
    K.toG E hA hB (K.padd p r) = K.toG E hA hB p + K.toG E hA hB r := by
  simp only [toG]
  rw [K.toP_padd hp.1 hr.1, toAffine_padd E hA hB hy0 htwo hp.2 hr.2]

/-! ### The scalar ladder

`pnsmul` is LSB-first, unlike the statement-surface `pnsmulFast`, so it is proved where the group
law lives: through `toG`, carrying the standard accumulator invariant. -/

/-- The ladder state after `i` steps: the accumulator holds `(n mod 2 ^ i) • A` and the base holds
`2 ^ i • A`, both well formed and representable. -/
private def LadderInv (A : SWPoint E) (n i : ℕ) (st : K.Pt × K.Pt) : Prop :=
  K.WV st.1 ∧ K.WV st.2 ∧ K.toG E hA hB st.1 = (n % 2 ^ i) • A
    ∧ K.toG E hA hB st.2 = (2 ^ i : ℕ) • A

include hy0 htwo in
private theorem ladder_step {A : SWPoint E} {n i : ℕ} {st : K.Pt × K.Pt}
    (h : K.LadderInv E hA hB A n i st) :
    K.LadderInv E hA hB A n (i + 1)
      ((if (n >>> i) &&& 1 = 1 then K.padd st.1 st.2 else st.1), K.padd st.2 st.2) := by
  obtain ⟨hv1, hv2, ha1, ha2⟩ := h
  have hbit : (n >>> i) &&& 1 = n / 2 ^ i % 2 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  have hmod : n % 2 ^ (i + 1) = n % 2 ^ i + 2 ^ i * (n / 2 ^ i % 2) := by
    rw [pow_succ, Nat.mod_mul]
  have hdouble : K.toG E hA hB (K.padd st.2 st.2) = (2 ^ (i + 1) : ℕ) • A := by
    rw [K.toG_padd E hA hB hy0 htwo hv2 hv2, ha2, ← two_nsmul, smul_smul, pow_succ]
    ring_nf
  refine ⟨?_, K.WV_padd hy0 htwo hv2 hv2, ?_, hdouble⟩
  · split
    · exact K.WV_padd hy0 htwo hv1 hv2
    · exact hv1
  · split
    · rename_i hodd
      rw [hbit] at hodd
      rw [K.toG_padd E hA hB hy0 htwo hv1 hv2, ha1, ha2, ← add_nsmul, hmod, hodd, Nat.mul_one]
    · rename_i heven
      rw [hbit] at heven
      have h0 : n / 2 ^ i % 2 = 0 := by omega
      rw [ha1, hmod, h0, Nat.mul_zero, Nat.add_zero]

include hy0 htwo in
/-- **The kernel ladder computes `n • ·`** in the affine group, for scalars below `2 ^ 256`
(all Pasta scalars).  Statement shape mirrors `Projective.Core.PPoint.pnsmulFast_spec`. -/
theorem pnsmul_spec {p : K.Pt} (hwf : K.WFP p) (hp : Valid (K.toP p)) (n : ℕ) (hn : n < 2 ^ 256) :
    K.WFP (K.pnsmul n p) ∧ Valid (K.toP (K.pnsmul n p)) ∧
      PPoint.toAffine E hA hB (K.toP (K.pnsmul n p))
        = n • PPoint.toAffine E hA hB (K.toP p) := by
  have base : ∀ m : ℕ, m ≤ 256 →
      K.LadderInv E hA hB (K.toG E hA hB p) n m ((List.range m).foldl
        (fun (st : K.Pt × K.Pt) i =>
          (if (n >>> i) &&& 1 = 1 then K.padd st.1 st.2 else st.1, K.padd st.2 st.2))
        (K.pid, p)) := by
    intro m
    induction m with
    | zero =>
        intro _
        simp only [List.range_zero, List.foldl_nil]
        refine ⟨K.WV_pid, ⟨hwf, hp⟩, ?_, ?_⟩
        · rw [toG_pid, pow_zero, Nat.mod_one, zero_nsmul]
        · rw [pow_zero, one_nsmul]
    | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append]
        exact K.ladder_step E hA hB hy0 htwo (ih (by omega))
  obtain ⟨⟨hw, hv⟩, -, hval, -⟩ := base 256 le_rfl
  rw [Nat.mod_eq_of_lt hn] at hval
  exact ⟨hw, hv, hval⟩

/-! ### The windowed Pippenger MSM

Window values get their affine meaning from `MsmProj.Core.pwindowValueFast_spec`.  The Horner
recombination is the one part that does not mirror `MsmProj.Core` (`c` doublings instead of
`pnsmulFast (2 ^ c)`), so it goes through `toG` directly, and `hornerList_windows_eq_msm` reconciles
the kernel's fixed `⌈256 / c⌉` windows with `Msm.numWindows`. -/

include hy0 htwo in
/-- The `c`-fold doubling is `2 ^ c • ·` in the affine group. -/
private theorem pdoublings_spec {p : K.Pt} (hp : K.WV p) (c : ℕ) :
    K.WV (K.pdoublings c p)
      ∧ K.toG E hA hB (K.pdoublings c p) = (2 ^ c : ℕ) • K.toG E hA hB p := by
  induction c with
  | zero =>
    rw [show K.pdoublings 0 p = p from rfl]
    exact ⟨hp, by rw [pow_zero, one_nsmul]⟩
  | succ k ih =>
    obtain ⟨hv, he⟩ := ih
    have hstep : K.pdoublings (k + 1) p = K.padd (K.pdoublings k p) (K.pdoublings k p) := by
      rw [pdoublings, List.range_succ, List.foldl_append]; rfl
    rw [hstep]
    refine ⟨K.WV_padd hy0 htwo hv hv, ?_⟩
    rw [K.toG_padd E hA hB hy0 htwo hv hv, he, ← two_nsmul, smul_smul, pow_succ]
    ring_nf

include hy0 htwo in
/-- The kernel's Horner recombination across windows is `Msm.hornerList` after `toG`. -/
private theorem hfold_spec (c : ℕ) (vals : List K.Pt) (h : ∀ v ∈ vals, K.WV v) :
    K.WV (vals.foldr (fun v acc => K.padd (K.pdoublings c acc) v) K.pid) ∧
      K.toG E hA hB (vals.foldr (fun v acc => K.padd (K.pdoublings c acc) v) K.pid)
        = Msm.hornerList (2 ^ c) (vals.map (K.toG E hA hB)) := by
  induction vals with
  | nil =>
    refine ⟨by rw [List.foldr_nil]; exact K.WV_pid, ?_⟩
    rw [List.foldr_nil, toG_pid, List.map_nil, Msm.hornerList, List.foldr_nil]
  | cons v xs ih =>
    have hv : K.WV v := h v (by simp)
    obtain ⟨hacc, heq⟩ := ih fun w hw => h w (by simp [hw])
    obtain ⟨hdv, hde⟩ := K.pdoublings_spec E hA hB hy0 htwo hacc c
    rw [List.foldr_cons]
    refine ⟨K.WV_padd hy0 htwo hdv hv, ?_⟩
    rw [K.toG_padd E hA hB hy0 htwo hdv hv, hde, heq, List.map_cons]
    simp only [Msm.hornerList, List.foldr_cons]

end Group

/-- **Horner recombination of `W` windows is the naive MSM**, whenever `W` base-`2 ^ c` digits
cover every scalar.  This is `Msm.pippenger_eq_msm` with the window count freed from
`Msm.numWindows` (the kernel fixes it at `⌈256 / c⌉`). -/
private theorem hornerList_windows_eq_msm {G : Type} [AddCommMonoid G] (c W : ℕ)
    (terms : List (ℕ × G)) (hW : ∀ t ∈ terms, t.1 < (2 ^ c) ^ W) :
    Msm.hornerList (2 ^ c) ((List.range W).map fun i => Msm.windowValue (2 ^ c) i terms)
      = (terms.map fun t => t.1 • t.2).sum := by
  have hb0 : 0 < 2 ^ c := by positivity
  have hpip : Msm.hornerList (2 ^ c)
        ((List.range W).map fun i => Msm.windowValue (2 ^ c) i terms)
      = ∑ i ∈ Finset.range W,
          (2 ^ c) ^ i • (terms.map fun t => Msm.digit (2 ^ c) i t.1 • t.2).sum := by
    rw [Msm.hornerList_eq, List.length_map, List.length_range]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Msm.getD_map_range _ _ _ hk, Msm.windowValue_eq (2 ^ c) k hb0]
  rw [hpip]
  have e1 : (terms.map fun t => t.1 • t.2)
      = terms.map fun t =>
          ∑ i ∈ Finset.range W, Msm.digit (2 ^ c) i t.1 • ((2 ^ c) ^ i • t.2) :=
    List.map_congr_left fun t ht => Msm.smul_eq_sum_digits (2 ^ c) hb0 W t.1 t.2 (hW t ht)
  rw [e1, Msm.list_sum_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Msm.smul_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_apply]
  rw [smul_comm]

variable (hy0 : ∀ x : F, ¬ OnCurve 0 5 (x, 0)) (htwo : (2 : F) ≠ 0)

include hy0 htwo in
/-- Each window value is well formed, representable, and affinely the `Msm` window value. -/
private theorem windowValue_spec (c i : ℕ) (terms : List (Limbs4 × K.Pt))
    (hwf : ∀ t ∈ terms, K.WFP t.2) (hv : ∀ t ∈ terms, Valid (K.toP t.2)) :
    K.WV (K.windowValue c i terms) ∧ K.toG E hA hB (K.windowValue c i terms)
      = Msm.windowValue (2 ^ c) i (terms.map fun t => (t.1.toNat, K.toG E hA hB t.2)) := by
  have hptv : ∀ p ∈ terms.map (fun t => (t.1.toNat, K.toP t.2)), Valid p.2 := by
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact hv t ht
  have hR := K.RM_windowValue c i terms hwf
  obtain ⟨hvw, hew⟩ := MsmProj.Core.pwindowValueFast_spec E hA hB hy0 htwo (2 ^ c) i _ hptv
  refine ⟨K.RM_valid hR hvw, ?_⟩
  rw [K.RM_toG E hA hB hR, hew, List.map_map]
  rfl

include hy0 htwo in
/-- The MSM of well-formed representable points is well formed and representable, and affinely the
Horner recombination of the window values. -/
private theorem msm_horner (c : ℕ) (terms : List (Limbs4 × K.Pt)) (hwf : ∀ t ∈ terms, K.WFP t.2)
    (hv : ∀ t ∈ terms, Valid (K.toP t.2)) :
    K.WV (K.msm c terms) ∧ K.toG E hA hB (K.msm c terms)
      = Msm.hornerList (2 ^ c) ((List.range ((256 + c - 1) / c)).map fun i =>
          Msm.windowValue (2 ^ c) i (terms.map fun t => (t.1.toNat, K.toG E hA hB t.2))) := by
  have hwin := fun i => K.windowValue_spec E hA hB hy0 htwo c i terms hwf hv
  have hvals : ∀ v ∈ (List.range ((256 + c - 1) / c)).map
      (fun i => K.windowValue c i terms), K.WV v := by
    intro v hvm
    rw [List.mem_map] at hvm
    obtain ⟨i, -, rfl⟩ := hvm
    exact (hwin i).1
  obtain ⟨hwv, heq⟩ := K.hfold_spec E hA hB hy0 htwo c _ hvals
  refine ⟨hwv, ?_⟩
  rw [msm, heq, List.map_map]
  exact congrArg _ (List.map_congr_left fun i _ => (hwin i).2)

include hy0 htwo E hA hB in
/-- The MSM of well-formed representable points is well formed and representable. -/
theorem WV_msm (c : ℕ) (terms : List (Limbs4 × K.Pt)) (hwf : ∀ t ∈ terms, K.WFP t.2)
    (hv : ∀ t ∈ terms, Valid (K.toP t.2)) : K.WV (K.msm c terms) :=
  (K.msm_horner E hA hB hy0 htwo c terms hwf hv).1

include hy0 htwo in
/-- **The kernel's windowed Pippenger MSM is the proven affine Pippenger** at the values of the
scalars.  Statement shape mirrors `MsmProj.Core.pippengerProjScatter_eq`. -/
theorem msm_spec (c : ℕ) (hc : 0 < c) (terms : List (Limbs4 × K.Pt))
    (hwf : ∀ t ∈ terms, K.WFP t.2) (hv : ∀ t ∈ terms, Valid (K.toP t.2)) :
    PPoint.toAffine E hA hB (K.toP (K.msm c terms))
      = Msm.pippenger c (terms.map fun t => (t.1.toNat, PPoint.toAffine E hA hB (K.toP t.2))) := by
  set aterms := terms.map fun t => (t.1.toNat, PPoint.toAffine E hA hB (K.toP t.2)) with haterms
  set W := (256 + c - 1) / c with hWdef
  have hcW : 256 ≤ c * W := by
    have h1 : c * W + (256 + c - 1) % c = 256 + c - 1 := by
      rw [hWdef]; exact Nat.div_add_mod (256 + c - 1) c
    have h2 : (256 + c - 1) % c < c := Nat.mod_lt _ hc
    obtain ⟨x, hx⟩ : ∃ x, c * W = x := ⟨_, rfl⟩
    rw [hx] at h1 ⊢
    omega
  have hbound : ∀ t ∈ aterms, t.1 < (2 ^ c) ^ W := by
    intro t ht
    rw [haterms, List.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    calc s.1.toNat < 2 ^ 256 := Limbs4.toNat_lt s.1
      _ ≤ (2 ^ c) ^ W := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) hcW
  rw [Msm.pippenger_eq_msm c hc, ← hornerList_windows_eq_msm c W aterms hbound]
  exact (K.msm_horner E hA hB hy0 htwo c terms hwf hv).2

/-! ### From affine points and arbitrary scalars -/

include hy0 htwo in
/-- **The kernel MSM is the naive sum**, from affine points and arbitrary natural scalars: the
points enter through `ofP`, and the scalars are reduced modulo an exponent `r` of the group, which
the kernel's 256 bits cover, and enter as four limbs.  The result is stated together with its
well-formedness, which a conversion out of Montgomery form needs. -/
theorem msm_eq_sum {r : ℕ} (hr : ∀ P : SWPoint E, r • P = 0) (hr0 : 0 < r) (hr256 : r ≤ 2 ^ 256)
    (ofP : PPoint F → K.Pt) (hof : ∀ P, K.RM (ofP P) P)
    (c : ℕ) (hc : 0 < c) (terms : List (ℕ × SWPoint E)) :
    K.WFP (K.msm c (terms.map fun t => (Limbs4.ofNat (t.1 % r), ofP (PPoint.ofAffine E t.2))))
      ∧ PPoint.toAffine E hA hB (K.toP (K.msm c
          (terms.map fun t => (Limbs4.ofNat (t.1 % r), ofP (PPoint.ofAffine E t.2)))))
        = (terms.map fun t => t.1 • t.2).sum := by
  set kterms := terms.map fun t => (Limbs4.ofNat (t.1 % r), ofP (PPoint.ofAffine E t.2)) with hk
  have hmem : ∀ s ∈ kterms, K.WFP s.2 ∧ Valid (K.toP s.2) := by
    intro s hs
    rw [hk, List.mem_map] at hs
    obtain ⟨t, -, rfl⟩ := hs
    refine ⟨(hof _).1, ?_⟩
    rw [(hof _).2]
    exact valid_ofAffine E hA hB t.2
  have hwf := fun s hs => (hmem s hs).1
  have hv := fun s hs => (hmem s hs).2
  refine ⟨(K.WV_msm E hA hB hy0 htwo c kterms hwf hv).1, ?_⟩
  rw [K.msm_spec E hA hB hy0 htwo c hc kterms hwf hv, Msm.pippenger_eq_msm c hc, List.map_map, hk,
    List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  have hmod : (Limbs4.ofNat (t.1 % r)).toNat • t.2 = t.1 • t.2 := by
    rw [Limbs4.ofNat_toNat, Nat.mod_eq_of_lt ((Nat.mod_lt _ hr0).trans_le hr256)]
    conv_rhs => rw [← Nat.mod_add_div t.1 r, add_nsmul, mul_nsmul, hr, nsmul_zero,
      _root_.add_zero]
  simp only [Function.comp_apply, (hof _).2, toAffine_ofAffine, hmod]

end Kernel

end Core

end CompElliptic.Curves.Pasta.Fast.ProjectiveMont
