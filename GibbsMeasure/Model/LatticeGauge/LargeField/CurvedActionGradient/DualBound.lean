/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.HolomorphicRemainderGradient
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.TransposedBound
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerChartCovariant

/-!
# The dual `(-3)` bound of the cubic remainder of the action on a domain sequence

T. Bałaban, CMP 102 (1985), 277, (90)–(96), pp. 291–292: on a domain sequence, at a background of
the class, the derivative `f(χ) = 𝒜′(χ) - 𝒜′(0) - 𝒜″(0) χ` of the cubic Taylor remainder of the
action satisfies `‖f(χ) h‖ ≤ K ‖χ‖² ∑_l ℓ(l)⁻³ ‖h(l)‖` in the covariant jet norm (43).

* `norm_fderiv_weightedWilsonActionC_sub_single_le_of_covariantGradScaling`: the
  bound at one link;
* `norm_fderiv_weightedWilsonActionC_sub_le_sum_of_covariantGradScaling`: the dual
  bound, and its curved joint witness;
* `exists_norm_remainder_apply_fderiv_linearizingMap_le_sq_covariantGrad`: the term (90) at the
  chart of the lift of `H_π` in the norm (43), the reduction of `TransposedBound` with its dual
  premise discharged.
-/

@[expose] public section

namespace LatticeGauge

open Finset Multiscale
open scoped _root_.Matrix ComplexOrder

attribute [local instance] Multiscale.instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- **The field and its covariant differences near a site, in the covariant jet norm**: on a
domain sequence separated by `ϱ ≥ 4 L`, for a field of covariant jet norm at most `r` (value
weights `≥ ℓ`, difference weights `≥ ℓ²`) and a link `l` with base site within distance `2` of `x`,
`‖Z(l)‖ ≤ L r ℓ(x)⁻¹` and `‖W_ν Z(l + e_ν) W_ν⁻¹ - Z(l)‖ ≤ L² r ℓ(x)⁻²`. -/
theorem norm_le_and_norm_unitaryConj_sub_le_of_torusDist_le_two
    {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {N K Mc : ℕ}
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {w : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hw : ∀ l, 0 < w l)
    {w' : LatticeLink (ι → ZMod (towerSize L N K)) ι × ι → ℝ} (hw' : ∀ k, 0 ≤ w' k)
    (hwl : ∀ l, Multiscale.layerScale L K Ω l.site ≤ w l)
    (hwl' : ∀ k, Multiscale.layerScale L K Ω k.1.site ^ 2 ≤ w' k)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {r : ℝ}
    (hZ : ‖ScaledSup.ofFun (covariantGradScaling (Pi.single · 1) W w hw w' hw') Z‖ ≤ r)
    {x : ι → ZMod (towerSize L N K)} {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : torusDist x l.site ≤ 2) :
    ‖Z l‖ ≤ L * r * (Multiscale.layerScale L K Ω x)⁻¹ ∧
      ∀ ν, ‖unitaryConj (W ⟨l.site, ν⟩) (Z ⟨l.site + Pi.single ν 1, l.dir⟩) - Z l‖ ≤
        L ^ 2 * r * ((Multiscale.layerScale L K Ω x)⁻¹) ^ 2 := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hpos : 0 < Multiscale.layerScale L K Ω x :=
    zero_lt_one.trans_le (Multiscale.one_le_layerScale NeZero.one_le x)
  have hcmp : Multiscale.layerScale L K Ω x ≤ L * Multiscale.layerScale L K Ω l.site :=
    Multiscale.layerScale_le_mul_of_torusDist_le_two NeZero.one_le
      hΩ.isMultiscaleGeometry.nested hΩ.separated_of_one_le hϱ hl
  refine ⟨?_, fun ν ↦ ?_⟩
  · have h1 := (mul_le_mul_of_nonneg_right (hwl l) (norm_nonneg (Z l))).trans
      ((weight_mul_norm_le_covariantGradScaling (Pi.single · 1) W hw hw' Z l).trans hZ)
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc ‖Z l‖ * Multiscale.layerScale L K Ω x ≤
          ‖Z l‖ * (L * Multiscale.layerScale L K Ω l.site) :=
          mul_le_mul_of_nonneg_left hcmp (norm_nonneg _)
      _ = L * (Multiscale.layerScale L K Ω l.site * ‖Z l‖) := by ring
      _ ≤ L * r := mul_le_mul_of_nonneg_left h1 hL0
  · have h1 := (mul_le_mul_of_nonneg_right (hwl' (l, ν)) (norm_nonneg _)).trans
      ((derWeight_mul_norm_le_covariantGradScaling (Pi.single · 1) W hw hw' Z l ν).trans hZ)
    have h2 := pow_le_pow_left₀ hpos.le hcmp 2
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 2)]
    calc ‖unitaryConj (W ⟨l.site, ν⟩) (Z ⟨l.site + Pi.single ν 1, l.dir⟩) - Z l‖ *
          Multiscale.layerScale L K Ω x ^ 2 ≤
          ‖unitaryConj (W ⟨l.site, ν⟩) (Z ⟨l.site + Pi.single ν 1, l.dir⟩) - Z l‖ *
            (L * Multiscale.layerScale L K Ω l.site) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = L ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 2 *
            ‖unitaryConj (W ⟨l.site, ν⟩) (Z ⟨l.site + Pi.single ν 1, l.dir⟩) - Z l‖) := by
          ring
      _ ≤ L ^ 2 * r := mul_le_mul_of_nonneg_left h1 (pow_nonneg hL0 2)

/-- **The plaquette defect near a site**: on a domain sequence separated by `ϱ ≥ 4 L`, at a
background with `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, a plaquette with base site within distance `2` of `x` has
`‖W(∂p) - 1‖ ≤ α L² ℓ(x)⁻²`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_torusDist_le_two
    {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {N K Mc : ℕ}
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / Multiscale.layerScale L K Ω p.site ^ 2)
    {x : ι → ZMod (towerSize L N K)} {p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι}
    (hp : torusDist x p.site ≤ 2) :
    ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      α * L ^ 2 * ((Multiscale.layerScale L K Ω x)⁻¹) ^ 2 := by
  have hpos (y : ι → ZMod (towerSize L N K)) : 0 < Multiscale.layerScale L K Ω y :=
    zero_lt_one.trans_le (Multiscale.one_le_layerScale NeZero.one_le y)
  have h2 := pow_le_pow_left₀ (hpos x).le (Multiscale.layerScale_le_mul_of_torusDist_le_two
    NeZero.one_le hΩ.isMultiscaleGeometry.nested hΩ.separated_of_one_le hϱ hp) 2
  rw [mul_pow] at h2
  have h3 := Multiscale.inv_le_mul_inv_of_le_mul (pow_pos (hpos x) 2) (pow_pos (hpos p.site) 2)
    h2
  refine (hW p).trans ?_
  rw [div_eq_mul_inv, inv_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 hα

/-- The coefficient of the stencil bound of the cubic remainder at the layered sizes
`a = L r t`, `g = L² r t²`, `δ = α L² t²`, `0 ≤ t ≤ 1`, is at most `c L⁴ (…) r² t³`. -/
theorem stencil_coefficient_le_mul_pow_three {c L r t α : ℝ} (hc : 0 ≤ c) (hL1 : 1 ≤ L)
    (hr : 0 ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hα : 0 ≤ α) :
    8 * (c * (20 * (L * r * t) * (L ^ 2 * r * t ^ 2) + 2 * (L ^ 2 * r * t ^ 2) ^ 2 +
        32 * (α * L ^ 2 * t ^ 2) * (L * r * t) ^ 2)) +
      16 * c * (α * L ^ 2 * t ^ 2) * (L * r * t) ^ 2 +
      64 / 3 * c * (L * r * t) ^ 3 * Real.exp (4 * (L * r * t)) ≤
      c * L ^ 4 * (8 * (22 + 32 * α) + 16 * α + 64 / 3 * r * Real.exp (4 * L * r)) * r ^ 2 *
        t ^ 3 := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
  have ht4 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
  have hL34 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hLr : 0 ≤ L * r := mul_nonneg hL0 hr
  have hE : Real.exp (4 * (L * r * t)) ≤ Real.exp (4 * L * r) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_of_le_one_right hLr ht1
    linarith
  have e1 : L ^ 3 * t ^ 3 ≤ L ^ 4 * t ^ 3 := mul_le_mul_of_nonneg_right hL34 ht3
  have e2 : L ^ 4 * t ^ 4 ≤ L ^ 4 * t ^ 3 := mul_le_mul_of_nonneg_left ht4 (pow_nonneg hL0 4)
  have e3 : α * L ^ 4 * t ^ 4 ≤ α * L ^ 4 * t ^ 3 :=
    mul_le_mul_of_nonneg_left ht4 (mul_nonneg hα (pow_nonneg hL0 4))
  have e4 : L ^ 3 * r * t ^ 3 * Real.exp (4 * (L * r * t)) ≤
      L ^ 4 * r * t ^ 3 * Real.exp (4 * L * r) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL34 hr) ht3) hE
      (Real.exp_pos _).le (mul_nonneg (mul_nonneg (pow_nonneg hL0 4) hr) ht3)
  have hb : 160 * (L ^ 3 * t ^ 3) + 16 * (L ^ 4 * t ^ 4) + 272 * (α * L ^ 4 * t ^ 4) +
      64 / 3 * (L ^ 3 * r * t ^ 3 * Real.exp (4 * (L * r * t))) ≤
      160 * (L ^ 4 * t ^ 3) + 16 * (L ^ 4 * t ^ 3) + 272 * (α * L ^ 4 * t ^ 3) +
      64 / 3 * (L ^ 4 * r * t ^ 3 * Real.exp (4 * L * r)) := by
    linarith
  calc _ = c * r ^ 2 * (160 * (L ^ 3 * t ^ 3) + 16 * (L ^ 4 * t ^ 4) +
        272 * (α * L ^ 4 * t ^ 4) + 64 / 3 * (L ^ 3 * r * t ^ 3 * Real.exp (4 * (L * r * t)))) := by
        ring
    _ ≤ c * r ^ 2 * (160 * (L ^ 4 * t ^ 3) + 16 * (L ^ 4 * t ^ 3) + 272 * (α * L ^ 4 * t ^ 3) +
        64 / 3 * (L ^ 4 * r * t ^ 3 * Real.exp (4 * L * r))) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg hc (sq_nonneg r))
    _ = _ := by ring

/-- The stencil bound of `norm_fderiv_weightedWilsonActionC_sub_single_le_of_stencil_univ` at the
link `⟨x, μ⟩` of a domain sequence, at the layered sizes `a = L r t`, `g = L² r t²`, `δ = α L² t²`,
`t = ℓ(x)⁻¹`. -/
theorem norm_fderiv_weightedWilsonActionC_sub_single_le_of_covariantGradScaling_site
    {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {N K Mc : ℕ}
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / Multiscale.layerScale L K Ω p.site ^ 2)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ u v, τ (u * v) = τ (v * u)) (hτs : ∀ u, τ (star u) = star (τ u))
    {w : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hw : ∀ l, 0 < w l)
    {w' : LatticeLink (ι → ZMod (towerSize L N K)) ι × ι → ℝ} (hw' : ∀ k, 0 ≤ w' k)
    (hwl : ∀ l, Multiscale.layerScale L K Ω l.site ≤ w l)
    (hwl' : ∀ k, Multiscale.layerScale L K Ω k.1.site ^ 2 ≤ w' k)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {r : ℝ}
    (hZ : ‖ScaledSup.ofFun (covariantGradScaling (Pi.single · 1) W w hw w' hw') Z‖ ≤ r)
    (x : ι → ZMod (towerSize L N K)) (μ : ι) (z : A) :
    ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) Z (Pi.single ⟨x, μ⟩ z) -
        fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) 0 (Pi.single ⟨x, μ⟩ z) -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W)) 0 Z
          (Pi.single ⟨x, μ⟩ z)‖ ≤
      ‖τ‖ * ‖z‖ * (8 * (((Fintype.card ι - 1 : ℕ) : ℝ) *
          (20 * (L * r * (Multiscale.layerScale L K Ω x)⁻¹) *
            (L ^ 2 * r * ((Multiscale.layerScale L K Ω x)⁻¹) ^ 2) +
          2 * (L ^ 2 * r * ((Multiscale.layerScale L K Ω x)⁻¹) ^ 2) ^ 2 +
          32 * (α * L ^ 2 * ((Multiscale.layerScale L K Ω x)⁻¹) ^ 2) *
            (L * r * (Multiscale.layerScale L K Ω x)⁻¹) ^ 2)) +
        16 * ((Fintype.card ι - 1 : ℕ) : ℝ) *
          (α * L ^ 2 * ((Multiscale.layerScale L K Ω x)⁻¹) ^ 2) *
          (L * r * (Multiscale.layerScale L K Ω x)⁻¹) ^ 2 +
        64 / 3 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L * r * (Multiscale.layerScale L K Ω x)⁻¹) ^ 3 *
          Real.exp (4 * (L * r * (Multiscale.layerScale L K Ω x)⁻¹))) := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 NeZero.one_le
  have hL0 : (0 : ℝ) ≤ L := zero_le_one.trans hL1
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hZ
  have hone : 1 ≤ Multiscale.layerScale L K Ω x := Multiscale.one_le_layerScale NeZero.one_le x
  have ht0 : 0 ≤ (Multiscale.layerScale L K Ω x)⁻¹ := inv_nonneg.2 (zero_le_one.trans hone)
  have hval (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (hl : torusDist x l.site ≤ 2) :
      ‖Z l‖ ≤ L * r * (Multiscale.layerScale L K Ω x)⁻¹ :=
    (norm_le_and_norm_unitaryConj_sub_le_of_torusDist_le_two hΩ hϱ W hw hw' hwl hwl' Z hZ hl).1
  have hgrad (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (ν : ι)
      (hl : torusDist x l.site ≤ 2) :
      ‖unitaryConj (W ⟨l.site, ν⟩) (Z ⟨l.site + Pi.single ν 1, l.dir⟩) - Z l‖ ≤
        L ^ 2 * r * ((Multiscale.layerScale L K Ω x)⁻¹) ^ 2 :=
    (norm_le_and_norm_unitaryConj_sub_le_of_torusDist_le_two hΩ hϱ W hw hw' hwl hwl' Z hZ
      hl).2 ν
  have hxp (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
      (hb : (⟨x, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ∈
        pathLinks (Pi.single · 1) p.site (squareWord p)) : torusDist x p.site ≤ 2 :=
    (torusDist_link_site_le_one_of_mem_pathLinks_squareWord hb).trans one_le_two
  have hxx : torusDist x x ≤ 2 := (torusDist_self x).trans_le zero_le_two
  have hxν (ν : ι) : torusDist x (x - Pi.single ν 1) ≤ 2 := by
    have h := torusDist_add_single_le (x - Pi.single ν 1) ν
    rw [sub_add_cancel] at h
    exact ((torusDist_comm _ _).trans_le h).trans one_le_two
  have ha0 : 0 ≤ L * r * (Multiscale.layerScale L K Ω x)⁻¹ := mul_nonneg (mul_nonneg hL0 hr0) ht0
  have hg0 : 0 ≤ L ^ 2 * r * ((Multiscale.layerScale L K Ω x)⁻¹) ^ 2 :=
    mul_nonneg (mul_nonneg (pow_nonneg hL0 2) hr0) (pow_nonneg ht0 2)
  have hδ0 : 0 ≤ α * L ^ 2 * ((Multiscale.layerScale L K Ω x)⁻¹) ^ 2 :=
    mul_nonneg (mul_nonneg hα (pow_nonneg hL0 2)) (pow_nonneg ht0 2)
  exact norm_fderiv_weightedWilsonActionC_sub_single_le_of_stencil_univ
    (Pi.single · 1) W τ hτ hτs Z x μ ha0 hg0 hδ0
    (fun p hb l hl ↦ hval l (torusDist_link_site_le_two_of_mem_pathLinks_squareWord hb hl))
    (fun p hb ↦ ⟨hgrad ⟨p.site, p.dir2⟩ p.dir1 (hxp p hb),
      hgrad ⟨p.site, p.dir1⟩ p.dir2 (hxp p hb)⟩)
    (fun p hb ↦ norm_plaquetteHolonomy_sub_one_le_of_torusDist_le_two hΩ hϱ W hα hW (hxp p hb))
    (fun ν ↦ ⟨hval _ hxx, hval _ hxx, hval _ (hxν ν), hval _ (hxν ν), hgrad ⟨x, ν⟩ μ hxx,
      hgrad ⟨x, μ⟩ ν hxx, hgrad ⟨x - Pi.single ν 1, ν⟩ μ (hxν ν),
      by simpa only [sub_add_cancel] using hgrad ⟨x - Pi.single ν 1, μ⟩ ν (hxν ν),
      by simpa only [sub_add_cancel] using hgrad ⟨x - Pi.single ν 1, ν⟩ ν (hxν ν)⟩) z

/-- **The derivative of the cubic Taylor remainder of the action at one link, on a domain
sequence**: in the setting of
`norm_fderiv_weightedWilsonActionC_sub_le_sum_of_covariantGradScaling`, in the
direction `z δ_b`, `‖𝒜′(Z) w - 𝒜′(0) w - 𝒜″(0) Z w‖ ≤ K r² ℓ(b)⁻³ ‖z‖`. -/
theorem norm_fderiv_weightedWilsonActionC_sub_single_le_of_covariantGradScaling
    {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {N K Mc : ℕ}
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / Multiscale.layerScale L K Ω p.site ^ 2)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ u v, τ (u * v) = τ (v * u)) (hτs : ∀ u, τ (star u) = star (τ u))
    {w : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hw : ∀ l, 0 < w l)
    {w' : LatticeLink (ι → ZMod (towerSize L N K)) ι × ι → ℝ} (hw' : ∀ k, 0 ≤ w' k)
    (hwl : ∀ l, Multiscale.layerScale L K Ω l.site ≤ w l)
    (hwl' : ∀ k, Multiscale.layerScale L K Ω k.1.site ^ 2 ≤ w' k)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {r : ℝ}
    (hZ : ‖ScaledSup.ofFun (covariantGradScaling (Pi.single · 1) W w hw w' hw') Z‖ ≤ r)
    (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (z : A) :
    ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) Z (Pi.single b z) -
        fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) 0 (Pi.single b z) -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W)) 0 Z
          (Pi.single b z)‖ ≤
      ‖τ‖ * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 *
          (8 * (22 + 32 * α) + 16 * α + 64 / 3 * r * Real.exp (4 * L * r)) * r ^ 2 *
        (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ * ‖z‖ := by
  obtain ⟨x, μ⟩ := b
  dsimp only
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 NeZero.one_le
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hZ
  have hone : 1 ≤ Multiscale.layerScale L K Ω x := Multiscale.one_le_layerScale NeZero.one_le x
  have hF := norm_fderiv_weightedWilsonActionC_sub_single_le_of_covariantGradScaling_site hΩ hϱ W
    hα hW τ hτ hτs hw hw' hwl hwl' Z hZ x μ z
  have key := stencil_coefficient_le_mul_pow_three (c := ((Fintype.card ι - 1 : ℕ) : ℝ))
    (Nat.cast_nonneg _) hL1 hr0 (inv_nonneg.2 (zero_le_one.trans hone))
    (inv_le_one_of_one_le₀ hone) hα
  have hτz : 0 ≤ ‖τ‖ * ‖z‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine (hF.trans (mul_le_mul_of_nonneg_left key hτz)).trans_eq ?_
  rw [inv_pow]
  ring

/-- **The dual `(-3)` bound of the derivative of the cubic Taylor remainder of the action** (CMP
102, (90)–(96), pp. 291–292, the bound `O(1) ε₃² (L^j η)⁻³` of the gradient of `V₀` in dual form,
the commutator terms (91)–(96) included): on a domain sequence separated by `ϱ ≥ 4 L`, at a
background with `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, for a cyclic `⋆`-functional `τ` and a field `Z` of
covariant jet norm at most `r` (value weights `≥ ℓ`, difference weights `≥ ℓ²`, `ℓ` the layered
scale of the base site), the action `𝒜` at unit weights satisfies
`‖𝒜′(Z) h - 𝒜′(0) h - 𝒜″(0) Z h‖ ≤ K r² ∑_l ℓ(l)⁻³ ‖h(l)‖` for every `h`,
`K = ‖τ‖ (d - 1) L⁴ (8 (22 + 32 α) + 16 α + (64/3) r e^{4 L r})`. -/
theorem norm_fderiv_weightedWilsonActionC_sub_le_sum_of_covariantGradScaling
    {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {N K Mc : ℕ}
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / Multiscale.layerScale L K Ω p.site ^ 2)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ u v, τ (u * v) = τ (v * u)) (hτs : ∀ u, τ (star u) = star (τ u))
    {w : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hw : ∀ l, 0 < w l)
    {w' : LatticeLink (ι → ZMod (towerSize L N K)) ι × ι → ℝ} (hw' : ∀ k, 0 ≤ w' k)
    (hwl : ∀ l, Multiscale.layerScale L K Ω l.site ≤ w l)
    (hwl' : ∀ k, Multiscale.layerScale L K Ω k.1.site ^ 2 ≤ w' k)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {r : ℝ}
    (hZ : ‖ScaledSup.ofFun (covariantGradScaling (Pi.single · 1) W w hw w' hw') Z‖ ≤ r)
    (h : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) Z h -
        fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) 0 h -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W)) 0 Z h‖ ≤
      ‖τ‖ * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 *
          (8 * (22 + 32 * α) + 16 * α + 64 / 3 * r * Real.exp (4 * L * r)) * r ^ 2 *
        ∑ l, (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖h l‖ := by
  obtain ⟨T, hT⟩ : ∃ T : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
      T = fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) Z -
        fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) 0 -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W)) 0 Z :=
    ⟨_, rfl⟩
  have hTv (v : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) Z v -
        fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) 0 v -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W)) 0 Z v =
      T v := by
    rw [hT, _root_.sub_apply, _root_.sub_apply]
  rw [hTv]
  have hs : T h = ∑ l, T (Pi.single l (h l)) := by
    conv_lhs => rw [← Finset.univ_sum_single h]
    exact map_sum T _ _
  rw [hs, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [← hTv]
  exact (norm_fderiv_weightedWilsonActionC_sub_single_le_of_covariantGradScaling
    hΩ hϱ W hα hW τ hτ hτs hw hw' hwl hwl' Z hZ l (h l)).trans_eq (by ring)

/-- **The term (90) of CMP 102 at the chart of the lift of `H_π`, in the norm (43)** (T. Bałaban,
CMP 102 (1985), 277, (90)–(96), pp. 291–292): with the constants chosen before the volume, for the
lift `H` of `H_π` on the covariant jet space `S` of (43), its linearising map `D`, the action `𝒜` at
unit weights of a cyclic `⋆`-functional `τ′` and `χ = A′ - H D(A′)`,
`‖(𝒜′(χ) - 𝒜′(0) - 𝒜″(0) χ)(δ_l u - H D′(A′) δ_l u)‖ ≤ K ‖τ′‖ ‖A′‖² ℓ(l)⁻³ ‖u‖`. Proof: the
reduction `exists_norm_apply_sub_toFun_fderiv_linearizingMap_le_of_dual`, its dual premise by
`norm_fderiv_weightedWilsonActionC_sub_le_sum_of_covariantGradScaling`, its premises on `H` by
`exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette` ((45), (46) both halves). -/
theorem exists_norm_remainder_apply_fderiv_linearizingMap_le_sq_covariantGrad
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * proj z) =
        Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * z)) :
    ∃ K₉ r₉ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ K₉ ∧ 0 < r₉ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = Matrix.diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z
        (selfAdjoint.adjointColour b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb)) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ τ' : A →L[ℂ] ℂ, (∀ u v, τ' (u * v) = τ' (v * u)) → (∀ u, τ' (star u) = star (τ' u)) →
        ∀ A' ∈ Metric.ball (0 : ScaledSup S) r₉,
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖(fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W)
                (ScaledSup.toFun (A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A'))) -
              fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W) 0 -
              fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W)) 0
                (ScaledSup.toFun (A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A'))))
            (ScaledSup.toFun (ScaledSup.ofFun S (Pi.single l u)) -
              ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀
                (fderiv ℂ Dl A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
            K₉ * ‖τ'‖ * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  have hL2 : 2 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine (exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ h ↦ h.elim fun B₀ h ↦ h.elim fun B₁ h ↦
      h.elim fun η₀ h ↦ h.elim fun η₁ h ↦ h.elim fun C₂ h ↦ h.elim fun Cc h ↦
        h.elim fun rc h ↦ h.elim fun εc h ↦ h.elim fun εJc h ↦ h.elim fun ϱc h ↦
          h.elim fun νc HC ↦ ?_
  obtain ⟨hμ0, hB₀, hB₁, hη₀, hη₁, hC₂, -, hrc, hεc, hεJc, HC⟩ := HC
  obtain ⟨α₀, hα₀, C, hC, ν₁, ϱ₁, R90⟩ :=
    exists_norm_apply_sub_toFun_fderiv_linearizingMap_le_of_dual (ι := ι) (A := A) hL2
  have hC0 : 0 ≤ C := hC
  have hμ : 0 < μ / 8 / 32 := by positivity
  obtain ⟨Bb, hBb⟩ : ∃ Bb : ℝ, Bb = η₀ + η₁ * εJc + (B₀ + B₁ * εJc) + 1 := ⟨_, rfl⟩
  have hBb0 : 0 < Bb := by
    have h1 := mul_nonneg hη₁ hεJc.le
    have h2 := mul_nonneg hB₁ hεJc.le
    rw [hBb]
    linarith only [h1, h2, hB₀, hη₀]
  obtain ⟨a₉, ha₉, HA⟩ := R90 Bb hBb0 (μ / 8 / 32 / 2) (μ / 8 / 32 / 4) (by positivity)
    (by positivity)
  obtain ⟨ϱ₂, H2⟩ := norm_sum_clm_fderiv_single_rate_witness (ι := ι) (A := A) (L := L)
    (δ := μ / 8 / 32 / 2) (by positivity) ((Fintype.card ι : ℤ) - 4)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min a₉ rc := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ lt_min ha₉ hrc
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 1 + Bb * (4 * C₂ * ρ) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    positivity
  obtain ⟨εm, hεm⟩ : ∃ εm : ℝ, εm = min εc α₀ := ⟨_, rfl⟩
  have hεm0 : 0 < εm := hεm ▸ lt_min hεc hα₀
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 *
      (8 * (22 + 32 * εm) + 16 * εm + 64 / 3 * (c₁ * ρ) * Real.exp (4 * L * (c₁ * ρ))) *
      c₁ ^ 2 := ⟨_, rfl⟩
  have hK'0 : 0 ≤ K' := by
    have h1 : 0 ≤ c₁ * ρ := mul_nonneg hc₁0 hρ0.le
    rw [hK']
    positivity
  obtain ⟨cR, hcR⟩ : ∃ cR : ℝ, cR = (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
      (L * (2 * Fintype.card ι * (L * (1 + 2 / (μ / 8 / 32 / 2 / 2 / 2)) *
        layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2 / 2 / 2 / 4)))) *
      (4 * L * C * Real.exp (μ / 8 / 32 / 2 * (2 * ((Fintype.card ι : ℝ) + 1) * L +
        Fintype.card ι))) *
      (Bb * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
        layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2)) := ⟨_, rfl⟩
  have hcR0 : 0 ≤ cR := by
    have h1 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 32 / 2 / 2 / 2 / 4)
    have h2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 32 / 2)
    rw [hcR]
    positivity
  refine ⟨(1 + cR * ρ) * K', ρ, εm, εJc,
    max (max ϱc ϱ₁) (max (4 * L) (max ϱ₂
      (2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / (μ / 8 / 32)))),
    max νc ν₁, mul_nonneg (by nlinarith [mul_nonneg hcR0 hρ0.le]) hK'0, hρ0, hεm0, hεJc,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
      H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl τ' hτ' hτs' A' hA' l u
  -- the thresholds
  have hεc' : ε ≤ εc := hεs.trans (hεm ▸ min_le_left _ _)
  have hεα : ε ≤ α₀ := hεs.trans (hεm ▸ min_le_right _ _)
  have hNc : νc ≤ N := (le_max_left _ _).trans hN
  have hN1 : ν₁ ≤ N := (le_max_right _ _).trans hN
  have hϱc : ϱc ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ1 : ϱ₁ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱL : 4 * (L : ℝ) ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ2 : ϱ₂ ≤ ϱ := (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hϱ
  have hρ1 : 2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / (μ / 8 / 32) ≤ ϱ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hA'n : ‖A'‖ < ρ := mem_ball_zero_iff.1 hA'
  have hA9 : ‖A'‖ < a₉ := hA'n.trans_le (hρ ▸ min_le_left _ _)
  have hAc : A' ∈ Metric.ball (0 : ScaledSup S) rc :=
    mem_ball_zero_iff.2 (hA'n.trans_le (hρ ▸ min_le_right _ _))
  -- the chart at the lift, in the norm (43)
  have hp := HC N K Mc hNc ϱ Ω hΩ hϱc W ε hε0 hεc' hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ H₀ hH₀ S hS
  have hBk : B₀ + B₁ * εJ ≤ Bb := by
    have h1 := mul_le_mul_of_nonneg_left hεJs hB₁
    have h2 := mul_nonneg hη₁ hεJc.le
    rw [hBb]
    linarith only [h1, h2, hη₀]
  have hηB : η₀ + η₁ * εJ ≤ Bb := by
    have h1 := mul_le_mul_of_nonneg_left hεJs hη₁
    have h2 := mul_nonneg hB₁ hεJc.le
    rw [hBb]
    linarith only [h1, h2, hB₀]
  have hker : ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
      (l' : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ fun j c ↦
          (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) l'‖ ≤
        Bb * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (layerCorner L K Ω l'.site)
          (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ := fun p w l' ↦
    (hp.2.2.2.1 p w l').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBk (Real.exp_pos _).le)
      (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg L) _))) (norm_nonneg w))
  have hHn : ‖retainedLift S b (retainedBonds L N K Ω) H₀‖ ≤ Bb := hp.2.2.1.trans hηB
  have hDA : ‖Dl A'‖ ≤ 4 * C₂ * ‖A'‖ ^ 2 := (hp.2.2.2.2.2.1 A' hAc).2.1
  have hrate := Multiscale.div_sub_one_le_rates_of_two_add_le hd hlog hμ hρ1
  have h2 := H2 ϱ hϱ2
  have hu1 : 0 < ϱ - 1 := by linarith [h2.1]
  have hkey : 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L ≤ (ϱ - 1) * (μ / 8 / 32) := by
    have h1 : 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / (μ / 8 / 32) ≤ ϱ - 1 := by
      linarith
    exact (div_le_iff₀ hμ).1 h1
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg hd hlog
  have hν1 : μ / 8 / 32 / 2 + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤
      μ / 8 / 32 := by
    have h1 : ((Fintype.card ι : ℝ) + 3) * Real.log L ≤ μ / 8 / 32 / 2 * (ϱ - 1) := by
      linarith
    have h3 := (div_le_iff₀ hu1).2 h1
    rw [mul_div_assoc] at h3
    linarith
  have hν2 : 2 * Fintype.card ι * Real.log L ≤ μ / 8 / 32 / 2 / 2 * (ϱ - 1) := by
    linarith
  have hSw : ∀ l', layerScale L K Ω l'.site ≤ S.weight l' := fun l' ↦ by
    rw [hS]
    exact layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l'
  -- the size of `χ = A′ - H D(A′)` in the norm (43)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')‖ :=
    ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ norm_nonneg _
  have hrc' : r ≤ c₁ * ‖A'‖ := by
    have h1 : ‖retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')‖ ≤
        Bb * (4 * C₂ * ‖A'‖ ^ 2) :=
      ((retainedLift S b (retainedBonds L N K Ω) H₀).le_opNorm _).trans
        (mul_le_mul hHn hDA (norm_nonneg _) hBb0.le)
    have h2 : ‖A'‖ ^ 2 ≤ ρ * ‖A'‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hA'n.le (norm_nonneg _)
    have h3 : Bb * (4 * C₂ * ‖A'‖ ^ 2) ≤ Bb * (4 * C₂ * ρ) * ‖A'‖ := by
      have h4 : 0 ≤ Bb * (4 * C₂) := mul_nonneg hBb0.le (by positivity)
      calc Bb * (4 * C₂ * ‖A'‖ ^ 2) = Bb * (4 * C₂) * ‖A'‖ ^ 2 := by ring
        _ ≤ Bb * (4 * C₂) * (ρ * ‖A'‖) := mul_le_mul_of_nonneg_left h2 h4
        _ = Bb * (4 * C₂ * ρ) * ‖A'‖ := by ring
    rw [hr, hc₁]
    calc ‖A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')‖ ≤
          ‖A'‖ + ‖retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')‖ := norm_sub_le _ _
      _ ≤ (1 + Bb * (4 * C₂ * ρ)) * ‖A'‖ := by linarith
  have hrρ : r ≤ c₁ * ρ := hrc'.trans (mul_le_mul_of_nonneg_left hA'n.le hc₁0)
  -- the dual bound at `χ`
  have hcoef : ‖τ'‖ * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 *
      (8 * (22 + 32 * ε) + 16 * ε + 64 / 3 * r * Real.exp (4 * L * r)) * r ^ 2 ≤
      K' * ‖τ'‖ * ‖A'‖ ^ 2 := by
    have hεεm : ε ≤ εm := hεs
    have hLr : 4 * (L : ℝ) * r ≤ 4 * L * (c₁ * ρ) :=
      mul_le_mul_of_nonneg_left hrρ (by positivity)
    have he : r * Real.exp (4 * L * r) ≤ c₁ * ρ * Real.exp (4 * L * (c₁ * ρ)) :=
      mul_le_mul hrρ (Real.exp_le_exp.2 hLr) (Real.exp_pos _).le (mul_nonneg hc₁0 hρ0.le)
    have hb1 : 8 * (22 + 32 * ε) + 16 * ε + 64 / 3 * r * Real.exp (4 * L * r) ≤
        8 * (22 + 32 * εm) + 16 * εm + 64 / 3 * (c₁ * ρ) * Real.exp (4 * L * (c₁ * ρ)) := by
      linarith
    have hb0 : 0 ≤ 8 * (22 + 32 * ε) + 16 * ε + 64 / 3 * r * Real.exp (4 * L * r) := by
      have := Real.exp_pos (4 * L * r)
      positivity
    have hb2 : r ^ 2 ≤ c₁ ^ 2 * ‖A'‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hr0 hrc' 2
    have hD0 : (0 : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 := by positivity
    have hτD : 0 ≤ ‖τ'‖ * (((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4) :=
      mul_nonneg (norm_nonneg _) hD0
    calc ‖τ'‖ * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 *
          (8 * (22 + 32 * ε) + 16 * ε + 64 / 3 * r * Real.exp (4 * L * r)) * r ^ 2 =
          ‖τ'‖ * (((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4) *
            (8 * (22 + 32 * ε) + 16 * ε + 64 / 3 * r * Real.exp (4 * L * r)) * r ^ 2 := by
          ring
      _ ≤ ‖τ'‖ * (((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4) *
            (8 * (22 + 32 * εm) + 16 * εm + 64 / 3 * (c₁ * ρ) *
              Real.exp (4 * L * (c₁ * ρ))) * (c₁ ^ 2 * ‖A'‖ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb1 hτD) hb2 (sq_nonneg _)
            (mul_nonneg hτD (hb0.trans hb1))
      _ = K' * ‖τ'‖ * ‖A'‖ ^ 2 := by
          rw [hK']
          ring
  have hε₁ : 0 ≤ K' * ‖τ'‖ * ‖A'‖ ^ 2 :=
    mul_nonneg (mul_nonneg hK'0 (norm_nonneg _)) (sq_nonneg _)
  have hdual : ∀ h, ‖(fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W)
        (ScaledSup.toFun (A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A'))) -
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W) 0 -
      fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W)) 0
        (ScaledSup.toFun (A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')))) h‖ ≤
      K' * ‖τ'‖ * ‖A'‖ ^ 2 * ∑ l', (layerScale L K Ω l'.site ^ 3)⁻¹ * ‖h l'‖ := fun h ↦ by
    rw [_root_.sub_apply, _root_.sub_apply]
    have hG := norm_fderiv_weightedWilsonActionC_sub_le_sum_of_covariantGradScaling hΩ hϱL W
      hε0 hW τ' hτ' hτs'
      (w := fun l' ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        K Ω l') (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (w' := fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _)
      (fun l' ↦ layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l')
      (fun k ↦ pow_le_pow_left₀ (layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).le
        (layerScale_le_pow_linkLayer (NeZero.pos L) K Ω k.1) 2)
      (ScaledSup.toFun (A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A'))) (r := r)
      (by subst hS; exact hr.symm.le) h
    refine hG.trans (mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun l' _ ↦ ?_))
    exact mul_nonneg (inv_nonneg.2 (pow_nonneg
      (layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).le 3)) (norm_nonneg _)
  -- the term (90) through the reduction R90
  have hR := HA N K Mc hN1 ϱ Ω hΩ hϱ1 W ε hε0 hεα hW
    (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) S hSw
    (retainedLift S b (retainedBonds L N K Ω) H₀) hp.1 hHn (μ / 8 / 32) hker hrate.1
    hrate.2.1 hrate.2.2 (μ / 8 / 32 / 2 / 2) (by positivity) h2.2.1 h2.2.2.1 h2.2.2.2.1
    (μ / 8 / 32 / 2) (by positivity) hν1 hν2 A' hA9 _ _ hε₁ hdual l u
  have hR' := hR.trans_eq (c := (1 + cR * ‖A'‖) * (K' * ‖τ'‖ * ‖A'‖ ^ 2) *
    (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) (by rw [hcR])
  have hinv : 0 ≤ (layerScale L K Ω l.site ^ 3)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).le 3)
  have h1 : 1 + cR * ‖A'‖ ≤ 1 + cR * ρ := by
    have := mul_le_mul_of_nonneg_left hA'n.le hcR0
    linarith
  refine hR'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 hε₁) hinv) (norm_nonneg u)).trans_eq ?_)
  ring

open scoped _root_.Matrix.Norms.L2Operator MatrixOrder in
/-- **Joint witness of the hypotheses of
`norm_fderiv_weightedWilsonActionC_sub_le_sum_of_covariantGradScaling` at a curved background**:
at `A = M₂(ℂ)`, depth `1`, `Ω j = univ` and `ϱ = 4 L`, with the trace, the weights `ℓ`, `ℓ²` and
the constant field `Z = 1`: the whole torus is a domain sequence, a background `W` with no
plaquette of the plane `(μ₀, ν₀)` equal to `1` has plaquettes within `α ℓ(p)⁻²` of `1`,
`0 < α ≤ α_*`, the trace is cyclic and `⋆`-compatible, and `Z ≠ 0`; the weight hypotheses hold
with equality and `r` is the covariant jet norm of `Z`. Exercises: (i) premise satisfiability,
jointly; (iii) the curvature and `Z ≠ 0`, in the same example. Not (ii). -/
theorem norm_fderiv_weightedWilsonActionC_sub_le_sum_of_covariantGradScaling_curved_witness
    {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀)
    {αs : ℝ} (hαs : 0 < αs) (N : ℕ) [NeZero N] :
    IsDomainSequence L N 1 1 (4 * L) (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) ∧
    ∃ (W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (α : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ 0 < α ∧ α ≤ αs ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          α / layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) p.site ^ 2) ∧
      (∀ u v : Matrix (Fin 2) (Fin 2) ℂ,
        LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℂ ℂ) (u * v) =
          LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℂ ℂ) (v * u)) ∧
      (∀ u : Matrix (Fin 2) (Fin 2) ℂ,
        LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℂ ℂ) (star u) =
          star (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℂ ℂ) u)) ∧
      (fun _ ↦ 1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
  refine ⟨⟨fun _ _ ↦ subset_refl _, fun _ _ _ y _ _ ↦ mem_univ y,
    fun _ _ x hx ↦ absurd (mem_univ x) hx⟩, ?_⟩
  obtain ⟨W, ε, _, hε, hεm, -, -, hW, -, hcurv⟩ :=
    exists_curved_plaquette_current_const_univ (n := towerSize L N 1) (L := L) hμν hαs
      (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ))
  refine ⟨W, ε, hcurv, hε, hεm, hW, fun u v ↦ Matrix.trace_mul_comm u v,
    fun u ↦ Matrix.trace_conjTranspose u, fun h ↦ ?_⟩
  exact one_ne_zero (congrFun h ⟨0, μ₀⟩)

/-- info: 'LatticeGauge.norm_le_and_norm_unitaryConj_sub_le_of_torusDist_le_two'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_le_and_norm_unitaryConj_sub_le_of_torusDist_le_two

/-- info: 'LatticeGauge.norm_plaquetteHolonomy_sub_one_le_of_torusDist_le_two'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_plaquetteHolonomy_sub_one_le_of_torusDist_le_two

/-- info: 'LatticeGauge.stencil_coefficient_le_mul_pow_three'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stencil_coefficient_le_mul_pow_three

/-- info:
'LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_single_le_of_covariantGradScaling_site'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_single_le_of_covariantGradScaling_site

/-- info: 'LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_single_le_of_covariantGradScaling'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_single_le_of_covariantGradScaling

/-- info: 'LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_le_sum_of_covariantGradScaling'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_le_sum_of_covariantGradScaling

/-- info:
'LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_le_sum_of_covariantGradScaling_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_le_sum_of_covariantGradScaling_curved_witness

/-- info: 'LatticeGauge.exists_norm_remainder_apply_fderiv_linearizingMap_le_sq_covariantGrad'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_remainder_apply_fderiv_linearizingMap_le_sq_covariantGrad

end LatticeGauge
