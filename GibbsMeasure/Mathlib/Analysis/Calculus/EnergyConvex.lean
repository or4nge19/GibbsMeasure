/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Topology.MetricSpace.Contracting.ClosedBall
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Convexity in the energy from a bound in any norm

Let `P` be a positive definite symmetric form on a finite-dimensional real normed space. An operator
which is symmetric for `P` has real eigenvalues, and each of them is bounded by the operator norm
for the given norm, which need not be the norm of `P`. So a function whose gradient for `P` is
`x + N x` is convex where `N'` is small in the given norm: its critical point is its minimum.

* `LinearMap.BilinForm.abs_apply_map_self_le_mul_of_norm_map_le`: `|P (x, K x)| ≤ q P (x, x)`;
* `LinearMap.BilinForm.add_mul_apply_sub_le_of_fderiv_eq`: the minimum at a critical point;
* `LinearMap.BilinForm.exists_add_mul_apply_sub_le_of_fderiv_eq`: the critical point exists.
-/

@[expose] public section

open Metric Set Filter Topology

namespace LinearMap.BilinForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : LinearMap.BilinForm ℝ E}

/-- **A symmetric operator is bounded in the energy by its operator norm for any norm**: if `P` is
positive definite and symmetric, `P (x, K y) = P (y, K x)` and `‖K x‖ ≤ q ‖x‖` in the norm of the
space, then `|P (x, K x)| ≤ q P (x, x)`. At a maximum `v` of `P (x, K x) / P (x, x)` on the unit
sphere, `K v = m v`, so `|m| ≤ q`. -/
theorem abs_apply_map_self_le_mul_of_norm_map_le (hP : ∀ x y, P x y = P y x)
    (hpos : ∀ x, x ≠ 0 → 0 < P x x) {K : E →ₗ[ℝ] E} (hK : ∀ x y, P x (K y) = P y (K x)) {q : ℝ}
    (hq : ∀ x, ‖K x‖ ≤ q * ‖x‖) (x : E) : |P x (K x)| ≤ q * P x x := by
  have key (K : E →ₗ[ℝ] E) (hK : ∀ x y, P x (K y) = P y (K x)) (hq : ∀ x, ‖K x‖ ≤ q * ‖x‖)
      (x : E) : P x (K x) ≤ q * P x x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hc (M : E →ₗ[ℝ] E) : Continuous fun y ↦ P y (M y) := by
      have h1 : Continuous fun y ↦ LinearMap.toContinuousLinearMap (P y) :=
        (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ P).continuous_of_finiteDimensional
      exact h1.clm_apply M.continuous_of_finiteDimensional
    have hs (y : E) (hy : y ≠ 0) : ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
    have hn (y : E) (hy : y ∈ sphere (0 : E) 1) : y ≠ 0 := ne_zero_of_mem_unit_sphere ⟨y, hy⟩
    obtain ⟨v, hv, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn ⟨_, hs x hx⟩
      ((hc K).continuousOn.div (hc LinearMap.id).continuousOn fun y hy ↦ (hpos y (hn y hy)).ne')
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = P v (K v) / P v v := ⟨_, rfl⟩
    have hv0 := hpos v (hn v hv)
    have hle (y : E) : P y (K y) ≤ m * P y y := by
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      have h1 : P (‖y‖⁻¹ • y) (K (‖y‖⁻¹ • y)) / P (‖y‖⁻¹ • y) (‖y‖⁻¹ • y) ≤ m :=
        (hmax (hs y hy)).trans_eq hm.symm
      have h2 : ‖y‖⁻¹ * ‖y‖⁻¹ ≠ 0 :=
        mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hy)) (inv_ne_zero (norm_ne_zero_iff.2 hy))
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc] at h1
      rw [mul_div_mul_left _ _ h2] at h1
      exact (div_le_iff₀ (hpos y hy)).1 h1
    -- the form `m P - P (·, K ·)` is semidefinite and vanishes at `v`
    let F : LinearMap.BilinForm ℝ E := m • P - P.compl₂ K
    have hF (y z : E) : F y z = m * P y z - P y (K z) := rfl
    have hFv (y : E) : F y v = 0 := by
      have h1 := F.apply_sq_le_of_symm (fun y ↦ by rw [hF]; linarith [hle y])
        ⟨fun y z ↦ by rw [RingHom.id_apply, hF, hF, hP y z, hK y z]⟩ y v
      have h2 : F v v = 0 := by rw [hF, hm, div_mul_cancel₀ _ hv0.ne', sub_self]
      rw [h2, mul_zero] at h1
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
    have hKv : K v = m • v := by
      by_contra h
      have h1 := hpos _ (sub_ne_zero.2 (Ne.symm h))
      have h2 := hFv (m • v - K v)
      rw [hF] at h2
      rw [map_sub, map_smul, smul_eq_mul, h2] at h1
      exact lt_irrefl _ h1
    have h1 := hq v
    rw [hKv, norm_smul, mem_sphere_zero_iff_norm.1 hv, mul_one, mul_one] at h1
    exact (hle x).trans (mul_le_mul_of_nonneg_right ((le_abs_self m).trans h1) (hpos x hx).le)
  refine abs_le.2 ⟨?_, key K hK hq x⟩
  have h := key (-K) (fun y z ↦ by simp [hK y z]) (fun y ↦ by simpa using hq y) x
  rw [LinearMap.neg_apply, map_neg] at h
  linarith

variable {f : E → ℝ} {N : E → E} {r : ℝ}

/-- **A critical point is the minimum on the ball**: let `f` have the gradient `x + N x` for the
positive definite symmetric form `P` on the ball of radius `r`, with `‖N'‖ ≤ 1/4` there in the norm
of the space. If `x₀ + N x₀ = 0`, then `f x₀ + ¼ P (x - x₀, x - x₀) ≤ f x` on the ball. -/
theorem add_mul_apply_sub_le_of_fderiv_eq (hP : ∀ x y, P x y = P y x)
    (hpos : ∀ x, x ≠ 0 → 0 < P x x) (hf : ∀ x ∈ ball (0 : E) r, DifferentiableAt ℝ f x)
    (hfd : ∀ x ∈ ball (0 : E) r, ∀ δ, fderiv ℝ f x δ = P δ (x + N x))
    (hN : ∀ x ∈ ball (0 : E) r, DifferentiableAt ℝ N x)
    (hq : ∀ x ∈ ball (0 : E) r, ‖fderiv ℝ N x‖ ≤ 1 / 4) {x₀ x : E} (hx₀ : x₀ ∈ ball (0 : E) r)
    (h0 : x₀ + N x₀ = 0) (hx : x ∈ ball (0 : E) r) :
    f x₀ + 1 / 4 * P (x - x₀) (x - x₀) ≤ f x := by
  -- `Λ y` is the functional `P (·, y)`
  let Λ : E →L[ℝ] E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ P.flip)
  have hΛ (y δ : E) : Λ y δ = P δ y := rfl
  have hfΛ (y : E) (hy : y ∈ ball (0 : E) r) : fderiv ℝ f y = Λ (y + N y) :=
    ContinuousLinearMap.ext fun δ ↦ hfd y hy δ
  -- `N'` is symmetric for `P`, because the second derivative of `f` is symmetric
  have hsym (y : E) (hy : y ∈ ball (0 : E) r) (v w : E) :
      P v (fderiv ℝ N y w) = P w (fderiv ℝ N y v) := by
    have h1 : HasFDerivAt (fun z ↦ Λ (z + N z))
        (Λ.comp (ContinuousLinearMap.id ℝ E + fderiv ℝ N y)) y :=
      Λ.hasFDerivAt.comp y ((hasFDerivAt_id y).add (hN y hy).hasFDerivAt)
    have h2 := second_derivative_symmetric_of_eventually (f := f)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ by
        rw [← hfΛ z hz]
        exact (hf z hz).hasFDerivAt) h1 v w
    have h3 (v w : E) : (Λ.comp (ContinuousLinearMap.id ℝ E + fderiv ℝ N y)) v w =
        P w v + P w (fderiv ℝ N y v) := map_add (P w) v _
    rw [h3, h3, hP w v] at h2
    linarith
  obtain ⟨d, hd⟩ : ∃ d, d = x - x₀ := ⟨_, rfl⟩
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x₀ + t • d ∈ ball (0 : E) r := by
    rw [hd]
    exact (convex_ball (0 : E) r).add_smul_sub_mem hx₀ hx ht
  have hline (t : ℝ) : HasDerivAt (fun t : ℝ ↦ x₀ + t • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x₀
  have hPd : 0 ≤ P d d := by
    rcases eq_or_ne d 0 with h | h
    · simp [h]
    · exact (hpos d h).le
  -- the derivative of `f` along the segment, less `t P (d, d) / 2`, is monotone
  have hh (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ P d (x₀ + t • d + N (x₀ + t • d)) - t * (1 / 2 * P d d))
        (P d (d + fderiv ℝ N (x₀ + t • d) d) - 1 * (1 / 2 * P d d)) t := by
    have h1 := (hline t).add ((hN _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t (hline t))
    exact ((LinearMap.toContinuousLinearMap (P d)).hasFDerivAt.comp_hasDerivAt t h1).sub
      ((hasDerivAt_id t).mul_const _)
  have hm1 : MonotoneOn (fun t : ℝ ↦ P d (x₀ + t • d + N (x₀ + t • d)) - t * (1 / 2 * P d d))
      (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hh t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hh t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht' := interior_subset ht
    rw [(hh t ht').deriv, map_add]
    have h1 := abs_apply_map_self_le_mul_of_norm_map_le hP hpos
      (K := (fderiv ℝ N (x₀ + t • d)).toLinearMap) (hsym _ (hmem t ht'))
      (fun y ↦ (fderiv ℝ N (x₀ + t • d)).le_of_opNorm_le (hq _ (hmem t ht')) y) d
    have h2 := (abs_le.1 h1).1
    change -(1 / 4 * P d d) ≤ P d (fderiv ℝ N (x₀ + t • d) d) at h2
    linarith
  have hnn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      t * (1 / 2 * P d d) ≤ P d (x₀ + t • d + N (x₀ + t • d)) := by
    have h1 := hm1 ⟨le_rfl, zero_le_one⟩ ht ht.1
    simp only [zero_smul, add_zero, h0, map_zero, zero_mul, sub_zero] at h1
    linarith
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ f (x₀ + t • d) - t ^ 2 * (1 / 4 * P d d))
        (P d (x₀ + t • d + N (x₀ + t • d)) - 2 * t * (1 / 4 * P d d)) t := by
    have h1 := (hf _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t (hline t)
    rw [hfd _ (hmem t ht)] at h1
    refine h1.sub ?_
    simpa using (hasDerivAt_pow 2 t).mul_const (1 / 4 * P d d)
  have hm2 : MonotoneOn (fun t : ℝ ↦ f (x₀ + t • d) - t ^ 2 * (1 / 4 * P d d))
      (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [(hg t (interior_subset ht)).deriv]
    linarith [hnn t (interior_subset ht)]
  have h1 := hm2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h2 : x₀ + d = x := by rw [hd, add_sub_cancel]
  simp only [zero_smul, add_zero, one_smul, h2, one_pow, one_mul] at h1
  rw [← hd]
  linarith

/-- **The critical point exists and is the minimum on the ball**: under the hypotheses of
`add_mul_apply_sub_le_of_fderiv_eq` and `2 ‖N 0‖ < r` there is `x₀` with `‖x₀‖ ≤ 2 ‖N 0‖` and
`x₀ + N x₀ = 0`, and `f x₀ + ¼ P (x - x₀, x - x₀) ≤ f x` for `‖x‖ < r`. -/
theorem exists_add_mul_apply_sub_le_of_fderiv_eq (hP : ∀ x y, P x y = P y x)
    (hpos : ∀ x, x ≠ 0 → 0 < P x x) (hf : ∀ x ∈ ball (0 : E) r, DifferentiableAt ℝ f x)
    (hfd : ∀ x ∈ ball (0 : E) r, ∀ δ, fderiv ℝ f x δ = P δ (x + N x))
    (hN : ∀ x ∈ ball (0 : E) r, DifferentiableAt ℝ N x)
    (hq : ∀ x ∈ ball (0 : E) r, ‖fderiv ℝ N x‖ ≤ 1 / 4) (hr : 2 * ‖N 0‖ < r) :
    ∃ x₀, ‖x₀‖ ≤ 2 * ‖N 0‖ ∧ x₀ + N x₀ = 0 ∧
      ∀ x ∈ ball (0 : E) r, f x₀ + 1 / 4 * P (x - x₀) (x - x₀) ≤ f x := by
  have hb : closedBall (0 : E) (2 * ‖N 0‖) ⊆ ball 0 r := closedBall_subset_ball hr
  have hlip : ∀ x ∈ closedBall (0 : E) (2 * ‖N 0‖), ∀ y ∈ closedBall (0 : E) (2 * ‖N 0‖),
      ‖N x - N y‖ ≤ 1 / 4 * ‖x - y‖ := fun x hx y hy ↦
    (convex_closedBall (0 : E) _).norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦ hN z (hb hz))
      (fun z hz ↦ hq z (hb hz)) hy hx
  have h00 : (0 : E) ∈ closedBall (0 : E) (2 * ‖N 0‖) := mem_closedBall_self (by positivity)
  obtain ⟨x₀, hx₀, he, -⟩ := exists_unique_sub_eq_of_lipschitz (fun x ↦ N 0 - N x)
    (r := 2 * ‖N 0‖) (by positivity) (fun x hx ↦ by
      have h1 := hlip 0 h00 x hx
      rw [zero_sub, norm_neg] at h1
      have h2 := mem_closedBall_zero_iff.1 hx
      linarith) (fun x hx y hy ↦ by
      rw [sub_sub_sub_cancel_left, norm_sub_rev x y]
      exact (hlip y hy x hx).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))) (-N 0) (by
      rw [norm_neg]
      linarith)
  have h0 : x₀ + N x₀ = 0 := by
    have h1 : x₀ - (N 0 - N x₀) = -N 0 := he
    have h2 : x₀ + N x₀ = x₀ - (N 0 - N x₀) + N 0 := by abel
    rw [h2, h1, neg_add_cancel]
  have h2 : ‖x₀‖ ≤ 2 * ‖N 0‖ := hx₀.trans (by linarith [norm_nonneg (N 0)])
  exact ⟨x₀, h2, h0, fun x hx ↦ add_mul_apply_sub_le_of_fderiv_eq hP hpos hf hfd hN hq
    (hb (mem_closedBall_zero_iff.2 h2)) h0 hx⟩

end LinearMap.BilinForm
