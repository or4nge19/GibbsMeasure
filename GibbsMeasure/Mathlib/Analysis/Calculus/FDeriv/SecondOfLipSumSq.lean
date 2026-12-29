/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SecondOfLipCauchy
public import GibbsMeasure.Mathlib.Analysis.Calculus.TaylorFDerivSecondOrder
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.SymmetricSumSq
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The nonlinear part of a function of fields in a sum of squares

If the first derivative of a complex differentiable `g : (ι → A) → F` moves from `g′(0)` by at most
`M ‖x_s‖ ∑_{b ∈ s} ‖δ b‖`, then `‖g z - g 0 - g′(0) z‖ ≤ 3 M ∑_{b ∈ s} ‖z b‖²` on the half region.

* `norm_sub_sub_fderiv_zero_apply_le_sum_sq_of_forall_norm_fderiv_sub_le`;
* `norm_comp_sub_sub_fderiv_zero_apply_le_sum_sq_of_forall_norm_fderiv_sub_le`: for `g ∘ T`.
-/
@[expose] public section

/-- If `g` is complex differentiable where `‖x_s‖ < e` and
`‖(g′(x) - g′(0)) δ‖ ≤ M ‖x_s‖ ∑_{b ∈ s} ‖δ b‖` there, then
`‖g z - g 0 - g′(0) z‖ ≤ 3 M ∑_{b ∈ s} ‖z b‖²` for `‖z_s‖ < e / 2` (the second derivative on the
half region, its symmetry, the sum-of-squares bound of a symmetric form, Taylor to second order). -/
theorem norm_sub_sub_fderiv_zero_apply_le_sum_sq_of_forall_norm_fderiv_sub_le
    {ι A F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FiniteDimensional ℂ A] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {g : (ι → A) → F} (s : Finset ι) {e M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ x : ι → A, ‖fun b ↦ if b ∈ s then x b else 0‖ < e → DifferentiableAt ℂ g x)
    (hb : ∀ x δ : ι → A, ‖fun b ↦ if b ∈ s then x b else 0‖ < e →
      ‖(fderiv ℂ g x - fderiv ℂ g 0) δ‖ ≤
        M * ‖fun b ↦ if b ∈ s then x b else 0‖ * ∑ b ∈ s, ‖δ b‖)
    {z : ι → A} (hz : ‖fun b ↦ if b ∈ s then z b else 0‖ < e / 2) :
    ‖g z - g 0 - fderiv ℂ g 0 z‖ ≤ 3 * M * ∑ b ∈ s, ‖z b‖ ^ 2 := by
  have he : 0 < e := by linarith [norm_nonneg (fun b ↦ if b ∈ s then z b else 0)]
  have hlt : e / 2 < e := by linarith
  obtain ⟨Pres, hP⟩ : ∃ Pres : (ι → A) →L[ℂ] (ι → A),
      ∀ x, Pres x = fun b ↦ if b ∈ s then x b else 0 := by
    refine ⟨ContinuousLinearMap.pi fun b ↦ if b ∈ s then ContinuousLinearMap.proj b else 0,
      fun x ↦ funext fun b ↦ ?_⟩
    by_cases hbs : b ∈ s <;> simp [hbs]
  obtain ⟨p, hpx⟩ : ∃ p : Seminorm ℂ (ι → A),
      ∀ x, p x = ‖fun b ↦ if b ∈ s then x b else 0‖ :=
    ⟨(normSeminorm ℂ (ι → A)).comp Pres.toLinearMap, fun x ↦ by
      rw [Seminorm.comp_apply, coe_normSeminorm, ContinuousLinearMap.coe_coe, hP x]⟩
  have hp : Continuous p := by
    have hfun : (p : (ι → A) → ℝ) = fun x ↦ ‖Pres x‖ := funext fun x ↦ by rw [hpx x, hP x]
    rw [hfun]
    exact continuous_norm.comp Pres.continuous
  have hS : IsOpen {y : ι → A | p y < e} := isOpen_lt hp continuous_const
  have hd' : ∀ y, p y < e → DifferentiableAt ℂ g y := fun y hy ↦ hd y (by rwa [hpx y] at hy)
  have han : ∀ y, p y < e → AnalyticAt ℂ g y := fun y hy ↦
    DifferentiableOn.analyticAt_of_finiteDimensional
      (fun w hw ↦ (hd' w hw).differentiableWithinAt) (hS.mem_nhds hy)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, p ((t : ℂ) • z) < e / 2 := fun t ht ↦ by
    rw [map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, hpx z]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz
  refine (norm_sub_sub_fderiv_zero_apply_le_of_norm_fderiv_fderiv_apply_le (𝕜 := ℂ) (g := g)
    (x := z) (K := 3 * (2 * M) * ∑ b ∈ s, ‖z b‖ ^ 2)
    (fun t ht ↦ hd' _ ((hseg t ht).trans hlt))
    (fun t ht ↦ (han _ ((hseg t ht).trans hlt)).fderiv.differentiableAt)
    (fun t ht ↦ ?_)).trans (le_of_eq (by ring))
  have hy := hseg t ht
  refine ContinuousLinearMap.norm_apply_apply_le_three_mul_sum_sq_of_symm
    (fderiv ℂ (fderiv ℂ g) ((t : ℂ) • z))
    (fun u v ↦ (han _ (hy.trans hlt)).contDiffAt.isSymmSndFDerivAt_of_omega u v)
    (mul_nonneg zero_le_two hM) s (fun u δ ↦ ?_) z
  have h2 := norm_fderiv_fderiv_apply_le_of_forall_norm_fderiv_sub_le p hp hM
    (Finset.sum_nonneg fun b _ ↦ norm_nonneg (δ b)) hd'
    (fun w hw ↦ by
      have h3 := hb w δ (by rwa [hpx w] at hw)
      rwa [← hpx w] at h3) hy u
  rwa [hpx u] at h2

/-- `norm_sub_sub_fderiv_zero_apply_le_sum_sq_of_forall_norm_fderiv_sub_le` for a composite `g ∘ T`
with a continuous linear map: the bound of `g′` is asked on `{‖P′ z′‖ < e}` in the directions
`T δ`, with `‖P′ (T x)‖ ≤ ‖x_s‖`. -/
theorem norm_comp_sub_sub_fderiv_zero_apply_le_sum_sq_of_forall_norm_fderiv_sub_le
    {ι A E' F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FiniteDimensional ℂ A] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {g : E' → F} (T : (ι → A) →L[ℂ] E') (P' : E' →L[ℂ] E')
    (s : Finset ι) {e M : ℝ} (hM : 0 ≤ M)
    (hPT : ∀ x : ι → A, ‖P' (T x)‖ ≤ ‖fun b ↦ if b ∈ s then x b else 0‖)
    (hd : ∀ z', ‖P' z'‖ < e → DifferentiableAt ℂ g z')
    (hb : ∀ (z' : E') (δ : ι → A), ‖P' z'‖ < e →
      ‖(fderiv ℂ g z' - fderiv ℂ g 0) (T δ)‖ ≤ M * ‖P' z'‖ * ∑ b ∈ s, ‖δ b‖)
    {z : ι → A} (hz : ‖fun b ↦ if b ∈ s then z b else 0‖ < e / 2) :
    ‖(g ∘ T) z - (g ∘ T) 0 - fderiv ℂ (g ∘ T) 0 z‖ ≤ 3 * M * ∑ b ∈ s, ‖z b‖ ^ 2 := by
  have hdz : ∀ x : ι → A, ‖fun b ↦ if b ∈ s then x b else 0‖ < e →
      HasFDerivAt (g ∘ T) ((fderiv ℂ g (T x)).comp T) x := fun x hx ↦
    (hd (T x) ((hPT x).trans_lt hx)).hasFDerivAt.comp x T.hasFDerivAt
  have h0 : ‖fun b ↦ if b ∈ s then (0 : ι → A) b else 0‖ < e := by
    have hz0 : (fun b ↦ if b ∈ s then (0 : ι → A) b else 0) = 0 := funext fun b ↦ by simp
    rw [hz0, norm_zero]
    linarith [norm_nonneg (fun b ↦ if b ∈ s then z b else 0)]
  refine norm_sub_sub_fderiv_zero_apply_le_sum_sq_of_forall_norm_fderiv_sub_le s hM
    (fun x hx ↦ (hdz x hx).differentiableAt) (fun x δ hx ↦ ?_) hz
  rw [(hdz x hx).fderiv, (hdz 0 h0).fderiv, map_zero]
  calc ‖((fderiv ℂ g (T x)).comp T - (fderiv ℂ g 0).comp T) δ‖
      = ‖(fderiv ℂ g (T x) - fderiv ℂ g 0) (T δ)‖ := by
        simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply]
    _ ≤ M * ‖P' (T x)‖ * ∑ b ∈ s, ‖δ b‖ := hb (T x) δ ((hPT x).trans_lt hx)
    _ ≤ M * ‖fun b ↦ if b ∈ s then x b else 0‖ * ∑ b ∈ s, ‖δ b‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPT x) hM)
          (Finset.sum_nonneg fun b _ ↦ norm_nonneg _)

/-! ### Axiom guards -/

/-- info:
'norm_sub_sub_fderiv_zero_apply_le_sum_sq_of_forall_norm_fderiv_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sub_sub_fderiv_zero_apply_le_sum_sq_of_forall_norm_fderiv_sub_le

/-- info:
'norm_comp_sub_sub_fderiv_zero_apply_le_sum_sq_of_forall_norm_fderiv_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_comp_sub_sub_fderiv_zero_apply_le_sum_sq_of_forall_norm_fderiv_sub_le
