/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.ConvexPotential.ClosedBall
public import GibbsMeasure.Mathlib.Probability.ConvexPotential.ExponentialMoments
public import GibbsMeasure.Mathlib.Probability.ConvexPotential.Integrable
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The Brascamp–Lieb inequality

The measure is `ν.tilted (-V)` on a finite-dimensional real normed space, for a Haar measure `ν` and
a `C²` potential `V`.

* `variance_tilted_le_integral`: if `F x` bounds `2 f'(x) ξ - V''(x)(ξ, ξ)` for every `ξ`, the
  variance of the `C¹` function `f` is at most the mean of `F`.
* `variance_tilted_le_integral_inverse`: the variance inequality of Brascamp and Lieb, with
  `F x = f'(x)(V''(x)⁻¹ f'(x))` for a positive definite second derivative; this is the least `F x`.
* `variance_tilted_le_integral_fderiv_apply`: the same for a convex potential, with any solution
  `a x` of `V''(x)(a x) = f'(x)` in place of the inverse.
* `variance_tilted_le_integral_norm_fderiv_sq`: the Poincaré inequality.

As by Bobkov and Ledoux, the inequality is deduced from the Prékopa–Leindler inequality. At the
midpoint, on a ball and with a small quadratic term in the potential, that inequality bounds the
product of the exponential moments of `ε f` and `-ε f` by the exponential moment of `ε² F / 2`. The
terms of second order in `ε` are the statement.

## References

* H. J. Brascamp, E. H. Lieb, *On extensions of the Brunn–Minkowski and Prékopa–Leindler theorems,
  including inequalities for log concave functions*, J. Funct. Anal. 22 (1976), 366–389.
* S. G. Bobkov, M. Ledoux, *From Brunn–Minkowski to Brascamp–Lieb and to logarithmic Sobolev
  inequalities*, Geom. Funct. Anal. 10 (2000), 1028–1052.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V f F G q : E → ℝ}

/-! ### Differences along a segment -/

theorem sub_le_two_mul_of_fderiv_le (hf : Differentiable ℝ f) (z k : E) {c : ℝ}
    (hc : ∀ t ∈ Icc (-1 : ℝ) 1, fderiv ℝ f (z + t • k) k ≤ c) :
    f (z + k) - f (z - k) ≤ 2 * c := by
  have hd (t : ℝ) :
      HasDerivAt (fun t : ℝ ↦ f (z - k + t • k)) (fderiv ℝ f (z - k + t • k) k) t := by
    have hl : HasDerivAt (fun t : ℝ ↦ z - k + t • k) k t := by
      simpa using ((hasDerivAt_id t).smul_const k).const_add (z - k)
    exact (hf _).hasFDerivAt.comp_hasDerivAt t hl
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope _ _ (two_pos (α := ℝ))
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) fun t _ ↦ hd t
  replace ht := Ioo_subset_Icc_self ht
  have h' : f (z - k + (2 : ℝ) • k) - f (z - k + (0 : ℝ) • k) =
      2 * fderiv ℝ f (z - k + t • k) k := by
    rw [h, sub_zero, mul_div_cancel₀ _ two_ne_zero]
  rw [show z - k + (2 : ℝ) • k = z + k by module, show z - k + (0 : ℝ) • k = z - k by module,
    show z - k + t • k = z + (t - 1) • k by module] at h'
  rw [h']
  exact mul_le_mul_of_nonneg_left (hc _ ⟨by linarith [ht.1], by linarith [ht.2]⟩) two_pos.le

theorem two_mul_add_le_of_le_fderiv_fderiv (hV : ContDiff ℝ 2 V) (z k : E) {c : ℝ}
    (hc : ∀ t ∈ Icc (-1 : ℝ) 1, c ≤ fderiv ℝ (fderiv ℝ V) (z + t • k) k k) :
    2 * V z + c ≤ V (z + k) + V (z - k) := by
  have h₁ := hV.add_fderiv_add_le z k (c := c) fun t ht ↦ hc t ⟨by linarith [ht.1], ht.2⟩
  have h₂ := hV.add_fderiv_add_le z (-k) (c := c) fun t ht ↦ by
    have h := hc (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [show z + t • -k = z + -t • k by module]
    simpa only [map_neg, neg_apply, neg_neg] using h
  rw [map_neg, show z + -k = z - k from (sub_eq_add_neg z k).symm] at h₂
  linarith

/-! ### A quadratic term -/

/-- A finite-dimensional space has a continuous quadratic form that bounds the square of the
norm. -/
theorem exists_quadratic (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ q : E → ℝ, Continuous q ∧
      (∀ z k, q (z + k) + q (z - k) = 2 * q z + 2 * q k) ∧ (∀ k, ‖k‖ ^ 2 ≤ q k) ∧
        ∀ (t : ℝ) (k : E), q (t • k) = t ^ 2 * q k := by
  let e := toEuclidean (E := E)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x, ‖e.symm x‖ ≤ C * ‖x‖ :=
    ⟨_, fun x ↦ (e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E).le_opNorm x⟩
  refine ⟨fun x ↦ (C * ‖e x‖) ^ 2, (continuous_const.mul e.continuous.norm).pow 2, fun z k ↦ ?_,
    fun k ↦ ?_, fun t k ↦ ?_⟩
  · have h := parallelogram_law_with_norm ℝ (e z) (e k)
    change (C * ‖e (z + k)‖) ^ 2 + (C * ‖e (z - k)‖) ^ 2 =
      2 * (C * ‖e z‖) ^ 2 + 2 * (C * ‖e k‖) ^ 2
    rw [map_add e z k, map_sub e z k]
    linear_combination C ^ 2 * h
  · have h := hC (e k)
    rw [e.symm_apply_apply] at h
    exact pow_le_pow_left₀ (norm_nonneg k) h 2
  · change (C * ‖e (t • k)‖) ^ 2 = t ^ 2 * (C * ‖e k‖) ^ 2
    rw [map_smul e t k, norm_smul, Real.norm_eq_abs]
    linear_combination (C * ‖e k‖) ^ 2 * sq_abs t

/-- A positive definite bilinear form on a finite-dimensional space is invertible, as a map to the
dual space. -/
theorem _root_.ContinuousLinearMap.isInvertible_of_pos [FiniteDimensional ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ ξ, ξ ≠ 0 → 0 < B ξ ξ) : B.IsInvertible := by
  have hinj : Function.Injective (B : E →ₗ[ℝ] E →L[ℝ] ℝ) := by
    refine (injective_iff_map_eq_zero (B : E →ₗ[ℝ] E →L[ℝ] ℝ)).mpr fun ξ hξ ↦ ?_
    by_contra h
    have h₁ : B ξ = 0 := hξ
    have h₂ := hB ξ h
    rw [h₁, zero_apply] at h₂
    exact h₂.false
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm.trans
      (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).finrank_eq
  exact ⟨(LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- With a quadratic term in the potential, the least bound for the derivative of `f` by the second
derivative of `V` is measurable, and bounded by the square of the norm of the derivative. -/
theorem exists_measurable_bound (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 1 f)
    (hconv : ∀ x ξ, 0 ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ) (hq₀ : ∀ k, ‖k‖ ^ 2 ≤ q k)
    (hqs : ∀ (t : ℝ) (k : E), q (t • k) = t ^ 2 * q k) [MeasurableSpace E] [BorelSpace E]
    (hF : ∀ x ξ, 2 * fderiv ℝ f x ξ ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ + F x) {η : ℝ} (hη : 0 < η) :
    ∃ G : E → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧ (∀ z, G z ≤ F z) ∧
      (∀ z, G z ≤ ‖fderiv ℝ f z‖ ^ 2 / η) ∧ ∀ ε, 0 < ε → ∀ z ξ, 2 * ε * fderiv ℝ f z ξ ≤
        fderiv ℝ (fderiv ℝ V) z ξ ξ + η * q ξ + ε ^ 2 * G z := by
  let g (z ξ : E) : ℝ := 2 * fderiv ℝ f z ξ - fderiv ℝ (fderiv ℝ V) z ξ ξ - η * q ξ
  have hle (z ξ : E) : g z ξ ≤ F z := by
    have h := mul_nonneg hη.le ((sq_nonneg _).trans (hq₀ ξ))
    change 2 * fderiv ℝ f z ξ - fderiv ℝ (fderiv ℝ V) z ξ ξ - η * q ξ ≤ F z
    linarith [hF z ξ]
  have hbdd (z : E) : BddAbove (range fun ξ ↦ g z ξ) := ⟨F z, forall_mem_range.mpr (hle z)⟩
  have hG (z ξ : E) : 2 * fderiv ℝ f z ξ - fderiv ℝ (fderiv ℝ V) z ξ ξ - η * q ξ ≤ ⨆ ξ, g z ξ :=
    le_ciSup (hbdd z) ξ
  have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hV' : Continuous (fderiv ℝ (fderiv ℝ V)) :=
    (hV.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hcont (ξ : E) : Continuous fun z ↦ g z ξ :=
    ((continuous_const.mul (hf'.clm_apply continuous_const)).sub
      ((hV'.clm_apply continuous_const).clm_apply continuous_const)).sub continuous_const
  refine ⟨fun z ↦ ⨆ ξ, g z ξ, (lowerSemicontinuous_ciSup hbdd fun ξ ↦
    (hcont ξ).lowerSemicontinuous).measurable, fun z ↦ ?_, fun z ↦ ciSup_le (hle z),
      fun z ↦ ciSup_le fun ξ ↦ ?_, fun ε hε z ξ ↦ ?_⟩
  · have hq : q 0 = 0 := by simpa using hqs 0 0
    have h := hG z 0
    simp only [map_zero, hq, mul_zero, sub_zero] at h
    exact h
  · have h₁ := (abs_le.mp ((Real.norm_eq_abs _).symm.trans_le ((fderiv ℝ f z).le_opNorm ξ))).2
    have h₂ := mul_le_mul_of_nonneg_left (hq₀ ξ) hη.le
    have h₃ : 2 * (‖fderiv ℝ f z‖ * ‖ξ‖) - η * ‖ξ‖ ^ 2 ≤ ‖fderiv ℝ f z‖ ^ 2 / η := by
      rw [le_div_iff₀ hη]
      linarith [sq_nonneg (‖fderiv ℝ f z‖ - η * ‖ξ‖)]
    change 2 * fderiv ℝ f z ξ - fderiv ℝ (fderiv ℝ V) z ξ ξ - η * q ξ ≤ _
    linarith [hconv z ξ]
  · have h := mul_le_mul_of_nonneg_left (hG z (ε⁻¹ • ξ)) (sq_nonneg ε)
    simp only [map_smul, smul_apply, smul_eq_mul, hqs] at h
    have hε' : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    have e : ε ^ 2 * (2 * (ε⁻¹ * fderiv ℝ f z ξ) -
        ε⁻¹ * (ε⁻¹ * fderiv ℝ (fderiv ℝ V) z ξ ξ) - η * (ε⁻¹ ^ 2 * q ξ)) =
          2 * ε * fderiv ℝ f z ξ - fderiv ℝ (fderiv ℝ V) z ξ ξ - η * q ξ := by
      linear_combination (2 * ε * fderiv ℝ f z ξ -
        (fderiv ℝ (fderiv ℝ V) z ξ ξ + η * q ξ) * (ε * ε⁻¹ + 1)) * hε'
    change 2 * ε * fderiv ℝ f z ξ ≤
      fderiv ℝ (fderiv ℝ V) z ξ ξ + η * q ξ + ε ^ 2 * ⨆ ξ, g z ξ
    linarith

/-! ### The midpoint -/

omit [NormedSpace ℝ E] in
/-- A continuous function changes by little under small displacements, uniformly over a compact set
of base points. -/
theorem _root_.IsCompact.exists_norm_add_sub_lt {Y : Type*} [NormedAddCommGroup Y] {T : E → Y}
    {K : Set E} (hK : IsCompact K) (hT : Continuous T) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ u : E, ‖u‖ < ρ → ‖T (x + u) - T x‖ < κ := by
  obtain ⟨ρ, hρ, h⟩ := Metric.mem_uniformity_dist.1 (hK.uniformContinuousAt_of_continuousAt T
    (fun x _ ↦ hT.continuousAt) (Metric.dist_mem_uniformity hκ))
  refine ⟨ρ, hρ, fun x hx u hu ↦ ?_⟩
  have h₁ : dist (T x) (T (x + u)) < κ := h (by rwa [dist_self_add_right]) hx
  rwa [dist_comm, dist_eq_norm] at h₁

/-- The derivative of a `C¹` function into any normed space changes by little under small
displacements, uniformly over a compact set of base points. -/
theorem _root_.ContDiff.exists_norm_fderiv_add_sub_lt {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {φ : E → Y} (hφ : ContDiff ℝ 1 φ) {K : Set E} (hK : IsCompact K) {κ : ℝ}
    (hκ : 0 < κ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ u : E, ‖u‖ < ρ →
      ‖fderiv ℝ φ (x + u) - fderiv ℝ φ x‖ < κ :=
  hK.exists_norm_add_sub_lt (hφ.continuous_fderiv (by norm_num)) hκ

/-- The inequality for the exponents at the ends `z + k`, `z - k` and at the midpoint `z` of a
segment in a compact convex set, for the potential `V + η * q`. Near the diagonal it is the bound of
`f'(z)` by `V''(z)`, and the quadratic term absorbs the errors; far from the diagonal the quadratic
term is larger than the increment of `ε * f`. -/
theorem eventually_add_le_two_mul (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 1 f)
    (hconv : ∀ x ξ, 0 ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ)
    (hq : ∀ z k, q (z + k) + q (z - k) = 2 * q z + 2 * q k) (hq₀ : ∀ k, ‖k‖ ^ 2 ≤ q k) {K : Set E}
    (hK : Convex ℝ K) (hKc : IsCompact K) {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ) (hκη : 2 * κ ≤ η)
    (hG₀ : ∀ z, 0 ≤ G z) (hG : ∀ ε, 0 < ε → ∀ z ξ, 2 * ε * fderiv ℝ f z ξ ≤
      fderiv ℝ (fderiv ℝ V) z ξ ξ + η * q ξ + ε ^ 2 * G z) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ z k, z + k ∈ K → z - k ∈ K →
      ε * f (z + k) - (V (z + k) + η * q (z + k)) +
          (-(ε * f (z - k)) - (V (z - k) + η * q (z - k))) ≤
        2 * (ε ^ 2 / 2 * (G z + κ) - (V z + η * q z)) := by
  obtain ⟨ρ₁, hρ₁, hsmall₁⟩ := hf.exists_norm_fderiv_add_sub_lt hKc hκ
  obtain ⟨ρ₂, hρ₂, hsmall₂⟩ :=
    (hV.fderiv_right (m := 1) (by norm_num)).exists_norm_fderiv_add_sub_lt hKc hκ
  obtain ⟨ρ, hρ, hle₁, hle₂⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ :=
    ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨L, hL⟩ := hKc.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by norm_num)).continuousOn
  have hεL : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * L < η * ρ := by
    have h : Continuous fun ε : ℝ ↦ ε * L := by fun_prop
    have h₀ : (0 : ℝ) * L < η * ρ := by
      rw [zero_mul]
      exact mul_pos hη hρ
    exact nhdsWithin_le_nhds ((h.tendsto 0).eventually (gt_mem_nhds h₀))
  filter_upwards [self_mem_nhdsWithin, hεL] with ε hε hεL z k hz₁ hz₂
  have hε : 0 < ε := hε
  have hr := norm_nonneg k
  have hA (A : E →L[ℝ] E →L[ℝ] ℝ) : |A k k| ≤ ‖A‖ * ‖k‖ ^ 2 :=
    ((Real.norm_eq_abs _).symm.trans_le (A.le_opNorm₂ k k)).trans_eq (by ring)
  have hseg (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : z + t • k ∈ K := by
    have h := hK hz₁ hz₂ (show 0 ≤ (1 + t) / 2 by linarith [ht.1])
      (show 0 ≤ (1 - t) / 2 by linarith [ht.2]) (by ring)
    rwa [show ((1 + t) / 2) • (z + k) + ((1 - t) / 2) • (z - k) = z + t • k by module] at h
  have hz : z ∈ K := by simpa using hseg 0 ⟨by norm_num, by norm_num⟩
  have hq₁ : η * (q (z + k) + q (z - k)) = η * (2 * q z + 2 * q k) := by rw [hq]
  have hq₂ := mul_le_mul_of_nonneg_left (hq₀ k) hη.le
  rcases lt_or_ge ‖k‖ ρ with hk | hk
  · have hu (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ‖fderiv ℝ f (z + t • k) - fderiv ℝ f z‖ < κ ∧
        ‖fderiv ℝ (fderiv ℝ V) (z + t • k) - fderiv ℝ (fderiv ℝ V) z‖ < κ := by
      have hk' : ‖t • k‖ < ρ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left hr (abs_le.mpr ht)).trans_lt hk
      exact ⟨hsmall₁ z hz _ (hk'.trans_le hle₁), hsmall₂ z hz _ (hk'.trans_le hle₂)⟩
    have h₁ := sub_le_two_mul_of_fderiv_le (hf.differentiable (by norm_num)) z k
      (c := fderiv ℝ f z k + κ * ‖k‖) fun t ht ↦ by
        have h := (abs_le.mp (((Real.norm_eq_abs _).symm.trans_le
          ((fderiv ℝ f (z + t • k) - fderiv ℝ f z).le_opNorm k)).trans
            (mul_le_mul_of_nonneg_right (hu t ht).1.le hr))).2
        rw [sub_apply] at h
        linarith
    have h₂ := two_mul_add_le_of_le_fderiv_fderiv hV z k
      (c := fderiv ℝ (fderiv ℝ V) z k k - κ * ‖k‖ ^ 2) fun t ht ↦ by
        have h := (abs_le.mp ((hA (fderiv ℝ (fderiv ℝ V) (z + t • k) -
          fderiv ℝ (fderiv ℝ V) z)).trans
            (mul_le_mul_of_nonneg_right (hu t ht).2.le (sq_nonneg ‖k‖)))).1
        simp only [sub_apply] at h
        linarith
    have h₃ := mul_le_mul_of_nonneg_left h₁ hε.le
    have h₄ := mul_nonneg hκ.le (sq_nonneg (‖k‖ - ε))
    have h₅ := mul_le_mul_of_nonneg_right hκη (sq_nonneg ‖k‖)
    linarith [hG ε hε z k]
  · have h₁ := sub_le_two_mul_of_fderiv_le (hf.differentiable (by norm_num)) z k (c := L * ‖k‖)
      fun t ht ↦ (abs_le.mp ((Real.norm_eq_abs _).symm.trans_le
        ((fderiv ℝ f (z + t • k)).le_of_opNorm_le (hL _ (hseg t ht)) k))).2
    have h₂ := two_mul_add_le_of_le_fderiv_fderiv hV z k (c := 0) fun t _ ↦ hconv _ k
    have h₃ := mul_le_mul_of_nonneg_left h₁ hε.le
    have h₄ := mul_le_mul_of_nonneg_right hεL.le hr
    have h₅ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hr) hη.le
    have h₆ := mul_nonneg (sq_nonneg ε) (add_nonneg (hG₀ z) hκ.le)
    linarith

/-! ### The inequality -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ν : Measure E)
  [ν.IsAddHaarMeasure]

/-- The inequality on a ball, with a quadratic term in the potential. -/
theorem variance_tilted_closedBall_le (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 1 f)
    (hconv : ∀ x ξ, 0 ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ) (hqc : Continuous q)
    (hq : ∀ z k, q (z + k) + q (z - k) = 2 * q z + 2 * q k) (hq₀ : ∀ k, ‖k‖ ^ 2 ≤ q k) {η : ℝ}
    (hη : 0 < η) (hGm : Measurable G) (hG₀ : ∀ z, 0 ≤ G z)
    (hGf : ∀ z, G z ≤ ‖fderiv ℝ f z‖ ^ 2 / η)
    (hG : ∀ ε, 0 < ε → ∀ z ξ, 2 * ε * fderiv ℝ f z ξ ≤
      fderiv ℝ (fderiv ℝ V) z ξ ξ + η * q ξ + ε ^ 2 * G z) {R : ℝ} (hR : 0 < R) :
    Var[f; (ν.restrict (closedBall 0 R)).tilted fun x ↦ -(V x + η * q x)] ≤
      ∫ x, G x ∂(ν.restrict (closedBall 0 R)).tilted fun x ↦ -(V x + η * q x) := by
  have hWc : Continuous fun x ↦ V x + η * q x := hV.continuous.add (continuous_const.mul hqc)
  have hK : Convex ℝ (closedBall (0 : E) R) := convex_closedBall 0 R
  have hKc : IsCompact (closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hKm : MeasurableSet (closedBall (0 : E) R) := isClosed_closedBall.measurableSet
  obtain ⟨L, hL⟩ := hKc.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hWc.continuousOn
  have hGL (z : E) (hz : z ∈ closedBall (0 : E) R) : G z ≤ L ^ 2 / η :=
    (hGf z).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hL z hz) 2) hη.le)
  have := isProbabilityMeasure_tilted_closedBall ν 0 hWc hR
  have hμ : ∀ᵐ x ∂(ν.restrict (closedBall 0 R)).tilted fun x ↦ -(V x + η * q x),
      x ∈ closedBall (0 : E) R := (tilted_absolutelyContinuous _ _).ae_le (ae_restrict_mem hKm)
  have hGi : Integrable G ((ν.restrict (closedBall 0 R)).tilted fun x ↦ -(V x + η * q x)) :=
    .of_bound hGm.aestronglyMeasurable (L ^ 2 / η) (hμ.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG₀ x)]
      exact hGL x hx)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨κ, hκ, hκδ, hκη⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ δ ∧ 2 * κ ≤ η :=
    ⟨min δ (η / 2), lt_min hδ (half_pos hη), min_le_left _ _,
      by linarith [min_le_right δ (η / 2)]⟩
  have h := variance_le_integral_of_integral_exp_le
    (μ := (ν.restrict (closedBall 0 R)).tilted fun x ↦ -(V x + η * q x)) (g := f)
    (H := fun x ↦ G x + κ) (C := max M (L ^ 2 / η + κ)) hf.continuous.aestronglyMeasurable
    (hGm.add_const κ).aestronglyMeasurable (hμ.mono fun x hx ↦ (hM x hx).trans (le_max_left _ _))
    (hμ.mono fun x hx ↦ ?_) ?_
  · rw [integral_add hGi (integrable_const κ), integral_const, probReal_univ, one_smul] at h
    exact h.trans (by linarith)
  · rw [abs_of_nonneg (add_nonneg (hG₀ x) hκ.le)]
    exact (by linarith [hGL x hx] : G x + κ ≤ L ^ 2 / η + κ).trans (le_max_right _ _)
  · filter_upwards [eventually_add_le_two_mul hV hf hconv hq hq₀ hK hKc hη hκ hκη hG₀ hG] with ε hε
    have hεf : Continuous fun x ↦ ε * f x := continuous_const.mul hf.continuous
    have hχ : Measurable fun x ↦ ε ^ 2 / 2 * (G x + κ) := (hGm.add_const κ).const_mul _
    refine integral_exp_tilted_mul_le_sq ν hK hKm hWc.measurable hεf.measurable hχ
      (integrableOn_closedBall 0 R (hεf.sub hWc).rexp)
      (integrableOn_closedBall 0 R (hεf.neg.sub hWc).rexp) ?_ hε
    refine .of_bound hKc.measure_lt_top (hχ.sub hWc.measurable).exp.aestronglyMeasurable
      (Real.exp (ε ^ 2 / 2 * (L ^ 2 / η + κ) + B)) ((ae_restrict_mem hKm).mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    have h₁ := (abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (hB x hx))).1
    have h₂ := mul_le_mul_of_nonneg_left (by linarith [hGL x hx] : G x + κ ≤ L ^ 2 / η + κ)
      (by positivity : (0 : ℝ) ≤ ε ^ 2 / 2)
    linarith

/-- **The Brascamp–Lieb inequality.** If `F x` bounds `2 f'(x) ξ - V''(x)(ξ, ξ)` for every `ξ`, the
variance of `f` under the probability measure with the density `exp (-V)` is at most the mean of
`F`. The hypothesis implies that `V` is convex and `F` nonnegative. -/
theorem variance_tilted_le_integral (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 1 f)
    (hF : ∀ x ξ, 2 * fderiv ℝ f x ξ ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ + F x)
    (hFi : Integrable F (ν.tilted fun x ↦ -V x)) :
    Var[f; ν.tilted fun x ↦ -V x] ≤ ∫ x, F x ∂ν.tilted fun x ↦ -V x := by
  by_cases hint : Integrable (fun x ↦ Real.exp (-V x)) ν
  swap
  · simp [tilted_of_not_integrable hint]
  have := isProbabilityMeasure_tilted hint
  have hconv (x ξ : E) : 0 ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ := by
    have h₀ : 0 < F x + 1 := by
      have h := hF x 0
      rw [map_zero, map_zero, mul_zero, zero_add] at h
      linarith
    have h := discrim_le_zero (a := fderiv ℝ (fderiv ℝ V) x ξ ξ) (b := -(2 * fderiv ℝ f x ξ))
      (c := F x + 1) fun t ↦ by
        have h := hF x (t • ξ)
        simp only [map_smul, smul_apply, smul_eq_mul] at h
        linarith
    rw [discrim] at h
    by_contra! hp
    linarith [mul_neg_of_neg_of_pos hp h₀, sq_nonneg (fderiv ℝ f x ξ)]
  obtain ⟨q, hqc, hq, hq₀, hqs⟩ := exists_quadratic E
  have hball (R : ℝ) (hR : 0 < R) : Var[f; (ν.restrict (closedBall 0 R)).tilted fun x ↦ -V x] ≤
      ∫ x, F x ∂(ν.restrict (closedBall 0 R)).tilted fun x ↦ -V x := by
    have := neZero_restrict_closedBall ν (0 : E) hR
    have hint' : Integrable (fun x ↦ Real.exp (-V x)) (ν.restrict (closedBall 0 R)) :=
      hint.integrableOn
    have hFi' : Integrable F ((ν.restrict (closedBall 0 R)).tilted fun x ↦ -V x) :=
      (integrable_tilted_iff hint' F).mpr ((integrable_tilted_iff hint F).mp hFi).integrableOn
    have hq₁ (x : E) : 0 ≤ q x := (sq_nonneg _).trans (hq₀ x)
    have hlim {h : E → ℝ} (hh : Integrable h ((ν.restrict (closedBall 0 R)).tilted fun x ↦ -V x)) :=
      tendsto_integral_tilted_neg_add_mul hint' hqc.aestronglyMeasurable hq₁ hh
    have := isProbabilityMeasure_tilted_closedBall ν 0 hV.continuous hR
    have hf₂ := memLp_tilted_closedBall ν hf.continuous V 0 R 2
    rw [variance_eq_sub hf₂]
    refine le_of_tendsto_of_tendsto ((hlim hf₂.integrable_sq).sub
      ((hlim (hf₂.integrable one_le_two)).pow 2)) (hlim hFi') ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη : 0 < η := hη
    obtain ⟨G, hGm, hG₀, hGF, hGf, hG⟩ := exists_measurable_bound hV hf hconv hq₀ hqs hF hη
    have hWc : Continuous fun x ↦ V x + η * q x := hV.continuous.add (continuous_const.mul hqc)
    have := isProbabilityMeasure_tilted_closedBall ν 0 hWc hR
    have h := variance_tilted_closedBall_le ν hV hf hconv hqc hq hq₀ hη hGm hG₀ hGf hG hR
    rw [variance_eq_sub (memLp_tilted_closedBall ν hf.continuous
      (fun x ↦ V x + η * q x) 0 R 2)] at h
    exact h.trans (integral_mono_of_nonneg (ae_of_all _ hG₀) (integrable_tilted_neg_add_mul hint'
      hqc.aestronglyMeasurable hq₁ hFi' hη.le) (ae_of_all _ hGF))
  have hlim {h : E → ℝ} (hh : Integrable h (ν.tilted fun x ↦ -V x)) :=
    tendsto_integral_tilted_closedBall 0 hint hh
  have hf₂ : MemLp f 2 (ν.tilted fun x ↦ -V x) := by
    obtain ⟨D, hD⟩ := (hlim hFi).isBoundedUnder_le
    refine memLp_two_tilted_of_variance_le 0 hV.continuous hint hf.continuous (D := D) ?_
    filter_upwards [eventually_map.mp hD, eventually_gt_atTop 0] with R hR hR₀
    exact (hball R hR₀).trans hR
  rw [variance_eq_sub hf₂]
  refine le_of_tendsto_of_tendsto ((hlim hf₂.integrable_sq).sub
    ((hlim (hf₂.integrable one_le_two)).pow 2)) (hlim hFi) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have := isProbabilityMeasure_tilted_closedBall ν 0 hV.continuous hR
  have h := hball R hR
  rwa [variance_eq_sub (memLp_tilted_closedBall ν hf.continuous V 0 R 2)] at h

/-- **The Brascamp–Lieb inequality** for a convex potential, with the solution `a x` of
`V''(x)(a x) = f'(x)`. -/
theorem variance_tilted_le_integral_fderiv_apply (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 1 f)
    (hconv : ∀ x ξ, 0 ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ) {a : E → E}
    (ha : ∀ x, fderiv ℝ (fderiv ℝ V) x (a x) = fderiv ℝ f x)
    (hai : Integrable (fun x ↦ fderiv ℝ f x (a x)) (ν.tilted fun x ↦ -V x)) :
    Var[f; ν.tilted fun x ↦ -V x] ≤ ∫ x, fderiv ℝ f x (a x) ∂ν.tilted fun x ↦ -V x := by
  refine variance_tilted_le_integral ν hV hf (fun x ξ ↦ ?_) hai
  have h := hconv x (ξ - a x)
  have hs := (hV.contDiffAt.isSymmSndFDerivAt (x := x)
    (by simp [minSmoothness_of_isRCLikeNormedField])) ξ (a x)
  have h₁ : fderiv ℝ (fderiv ℝ V) x (a x) ξ = fderiv ℝ f x ξ := by rw [ha x]
  have h₂ : fderiv ℝ (fderiv ℝ V) x (a x) (a x) = fderiv ℝ f x (a x) := by rw [ha x]
  simp only [map_sub, sub_apply] at h
  linarith

/-- **The Brascamp–Lieb inequality** in its classical form: the second derivative of `V` is positive
definite, and its inverse at `x` is applied to the derivative of `f`. -/
theorem variance_tilted_le_integral_inverse (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 1 f)
    (hpos : ∀ x ξ, ξ ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x ξ ξ)
    (hi : Integrable (fun x ↦ fderiv ℝ f x ((fderiv ℝ (fderiv ℝ V) x).inverse (fderiv ℝ f x)))
      (ν.tilted fun x ↦ -V x)) :
    Var[f; ν.tilted fun x ↦ -V x] ≤
      ∫ x, fderiv ℝ f x ((fderiv ℝ (fderiv ℝ V) x).inverse (fderiv ℝ f x))
        ∂ν.tilted fun x ↦ -V x := by
  refine variance_tilted_le_integral_fderiv_apply ν hV hf (fun x ξ ↦ ?_)
    (a := fun x ↦ (fderiv ℝ (fderiv ℝ V) x).inverse (fderiv ℝ f x))
    (fun x ↦ (ContinuousLinearMap.isInvertible_of_pos (hpos x)).self_apply_inverse _) hi
  rcases eq_or_ne ξ 0 with rfl | h
  · rw [map_zero]
  · exact (hpos x ξ h).le

/-- **The Poincaré inequality** for a potential whose second derivative is bounded below. -/
theorem variance_tilted_le_integral_norm_fderiv_sq (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 1 f)
    {m : ℝ} (hm : 0 < m) (hess : ∀ x ξ : E, m * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ)
    (hf' : MemLp (fderiv ℝ f) 2 (ν.tilted fun x ↦ -V x)) :
    Var[f; ν.tilted fun x ↦ -V x] ≤
      m⁻¹ * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂ν.tilted fun x ↦ -V x := by
  rw [← integral_const_mul]
  refine variance_tilted_le_integral ν hV hf (fun x ξ ↦ ?_) (hf'.norm.integrable_sq.const_mul _)
  have h₁ := (abs_le.mp ((Real.norm_eq_abs _).symm.trans_le ((fderiv ℝ f x).le_opNorm ξ))).2
  have h₂ : 2 * (‖fderiv ℝ f x‖ * ‖ξ‖) - m * ‖ξ‖ ^ 2 ≤ m⁻¹ * ‖fderiv ℝ f x‖ ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀ hm]
    linarith [sq_nonneg (‖fderiv ℝ f x‖ - m * ‖ξ‖)]
  linarith [hess x ξ]

end ProbabilityTheory
