/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.LinearConstraint
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.Lebesgue.PrekopaLeindler

/-!
# Gaussian measures are log-concave; Anderson's inequality along a line

* `ProbabilityTheory.multivariateGaussianPDF_rpow_mul_rpow_le`: the Gaussian density
  `p(x) ∝ exp (-(1/2) (x - m)ᵀ A (x - m))` is log-concave, from the convexity of a positive
  semidefinite quadratic form along segments
  (`Matrix.PosSemidef.dotProduct_mulVec_smul_add_smul_le`).
* `ProbabilityTheory.multivariateGaussianPi_rpow_mul_rpow_le`,
  `ProbabilityTheory.multivariateGaussian_rpow_mul_rpow_le`: **Gaussian measures are
  log-concave**, `N(B)^(1-a) N(C)^a ≤ N(D)` whenever `(1 - a) • B + a • C ⊆ D` and `0 < a < 1`,
  for the density measures and for every (possibly degenerate) `multivariateGaussian μ S`. The
  first is the Prékopa–Leindler inequality (`MeasureTheory.lintegral_rpow_mul_lintegral_rpow_le`)
  applied to `𝟙_B p`, `𝟙_C p`, `𝟙_D p`; the second transports it along
  `ProbabilityTheory.multivariateGaussian_eq_map_multivariateGaussianPi`, which exhibits
  `N(μ, S)` as the image of the standard Gaussian density measure under `y ↦ μ + √S y`.
* `ProbabilityTheory.multivariateGaussian_zero_map_neg`: centred Gaussian measures are symmetric.
* `ProbabilityTheory.multivariateGaussian_setOf_add_smul_mem_le`: **Anderson's inequality along a
  line** — for a centred Gaussian measure and a measurable convex set `K = -K`, the function
  `t ↦ N{x | x + t v ∈ K}` is even and log-concave, hence nonincreasing in `|t|`.

Searched: Mathlib at the pin (no Prékopa–Leindler, Brunn–Minkowski, log-concave measure or
Anderson inequality); open Mathlib PRs ("Prekopa", "Brunn-Minkowski", "log-concave", "Anderson"):
#44928 (Prékopa–Leindler, Weiyi Wang) is consumed through its staged copy
`GibbsMeasure.Mathlib.MeasureTheory.Integral.Lebesgue.PrekopaLeindler`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal Pointwise Real MatrixOrder

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The quadratic form of a positive semidefinite real matrix is convex along segments:
`q((1-a) u + a w) ≤ (1-a) q(u) + a q(w)` for `0 ≤ a ≤ 1`. -/
theorem _root_.Matrix.PosSemidef.dotProduct_mulVec_smul_add_smul_le {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (u w : ι → ℝ) :
    ((1 - a) • u + a • w) ⬝ᵥ A *ᵥ ((1 - a) • u + a • w) ≤
      (1 - a) * (u ⬝ᵥ A *ᵥ u) + a * (w ⬝ᵥ A *ᵥ w) := by
  have hsymm : u ⬝ᵥ A *ᵥ w = w ⬝ᵥ A *ᵥ u := by
    have hAt : Aᵀ = A := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hA.isHermitian
    rw [dotProduct_mulVec, ← mulVec_transpose, hAt, dotProduct_comm]
  have hδ := hA.dotProduct_mulVec_nonneg (u - w)
  simp only [star_trivial, mulVec_sub, dotProduct_sub, sub_dotProduct] at hδ
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  rw [hsymm] at hδ ⊢
  nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]

/-- **The Gaussian density is log-concave.** For `A` positive definite and `0 ≤ a ≤ 1`,
`p((1-a) x + a y) ≥ p(x)^(1-a) p(y)^a` for the density `p` of `multivariateGaussianPi A m`. -/
theorem multivariateGaussianPDF_rpow_mul_rpow_le {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (m : ι → ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (x y : ι → ℝ) :
    multivariateGaussianPDF A m x ^ (1 - a) * multivariateGaussianPDF A m y ^ a ≤
      multivariateGaussianPDF A m ((1 - a) • x + a • y) := by
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  simp only [multivariateGaussianPDF]
  rw [ENNReal.ofReal_rpow_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _) h1a,
    ENNReal.ofReal_rpow_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _) ha0,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (multivariateGaussianPDFReal_nonneg _ _ _) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set c := Real.sqrt (A.det / (2 * π) ^ Fintype.card ι)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hz : (1 - a) • x + a • y - m = (1 - a) • (x - m) + a • (y - m) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, sub_add_cancel, one_smul]
  simp only [multivariateGaussianPDFReal]
  rw [Real.mul_rpow hc (Real.exp_pos _).le, Real.mul_rpow hc (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul, mul_mul_mul_comm, ← Real.rpow_add' hc (by norm_num),
    sub_add_cancel, Real.rpow_one, ← Real.exp_add, hz]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc
  have := hA.posSemidef.dotProduct_mulVec_smul_add_smul_le ha0 ha1 (x - m) (y - m)
  nlinarith

/-- **Gaussian density measures are log-concave.** For `A` positive definite, `0 < a < 1` and
measurable `B C D` with `(1 - a) • B + a • C ⊆ D`,
`N(B)^(1-a) N(C)^a ≤ N(D)` for `N = multivariateGaussianPi A m`. -/
theorem multivariateGaussianPi_rpow_mul_rpow_le {A : Matrix ι ι ℝ} (hA : A.PosDef) (m : ι → ℝ)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {B C D : Set (ι → ℝ)} (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hD : MeasurableSet D) (hBCD : (1 - a) • B + a • C ⊆ D) :
    multivariateGaussianPi A m B ^ (1 - a) * multivariateGaussianPi A m C ^ a ≤
      multivariateGaussianPi A m D := by
  simp only [multivariateGaussianPi, withDensity_apply _ hB, withDensity_apply _ hC,
    withDensity_apply _ hD, ← lintegral_indicator hB, ← lintegral_indicator hC,
    ← lintegral_indicator hD]
  refine lintegral_rpow_mul_lintegral_rpow_le volume ha0.le ha1.le
    ((measurable_multivariateGaussianPDF A m).indicator hB)
    ((measurable_multivariateGaussianPDF A m).indicator hC)
    ((measurable_multivariateGaussianPDF A m).indicator hD) fun x y ↦ ?_
  by_cases hx : x ∈ B
  · by_cases hy : y ∈ C
    · have hxy : (1 - a) • x + a • y ∈ D :=
        hBCD (Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy))
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
      exact multivariateGaussianPDF_rpow_mul_rpow_le hA m ha0.le ha1.le x y
    · rw [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos ha0, mul_zero]
      exact zero_le
  · rw [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (sub_pos.mpr ha1), zero_mul]
    exact zero_le

/-- Every Gaussian measure `N(μ, S)` on `EuclideanSpace ℝ ι` is the image of the standard
Gaussian density measure on `ι → ℝ` under the affine map `y ↦ μ + √S y`. -/
theorem multivariateGaussian_eq_map_multivariateGaussianPi (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) :
    multivariateGaussian μ S = (multivariateGaussianPi 1 0).map
      fun y ↦ μ + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 y) := by
  have hstd : (multivariateGaussianPi (1 : Matrix ι ι ℝ) 0).map (WithLp.toLp 2) =
      stdGaussian (EuclideanSpace ℝ ι) := by
    rw [map_toLp_multivariateGaussianPi PosDef.one 0, inv_one]
    exact multivariateGaussian_zero_one
  rw [multivariateGaussian, ← hstd, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **Gaussian measures are log-concave.** For every Gaussian measure `N(μ, S)` on
`EuclideanSpace ℝ ι` (possibly degenerate), `0 < a < 1` and measurable `B C D` with
`(1 - a) • B + a • C ⊆ D`, `N(B)^(1-a) N(C)^a ≤ N(D)`. -/
theorem multivariateGaussian_rpow_mul_rpow_le (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {B C D : Set (EuclideanSpace ℝ ι)}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hBCD : (1 - a) • B + a • C ⊆ D) :
    multivariateGaussian μ S B ^ (1 - a) * multivariateGaussian μ S C ^ a ≤
      multivariateGaussian μ S D := by
  set ψ : (ι → ℝ) → EuclideanSpace ℝ ι :=
    fun y ↦ μ + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 y) with hψ
  have hψm : Measurable ψ := by fun_prop
  have haff : ∀ x y, ψ ((1 - a) • x + a • y) = (1 - a) • ψ x + a • ψ y := fun x y ↦ by
    simp only [hψ, WithLp.toLp_add, WithLp.toLp_smul, map_add, map_smul]
    module
  rw [multivariateGaussian_eq_map_multivariateGaussianPi, Measure.map_apply hψm hB,
    Measure.map_apply hψm hC, Measure.map_apply hψm hD]
  refine multivariateGaussianPi_rpow_mul_rpow_le PosDef.one 0 ha0 ha1 (hψm hB) (hψm hC) (hψm hD)
    ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  change ψ ((1 - a) • x + a • y) ∈ D
  rw [haff]
  exact hBCD (Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy))

/-- A centred Gaussian measure is symmetric: `N(0, S)` is invariant under `x ↦ -x`. -/
theorem multivariateGaussian_zero_map_neg {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (fun x ↦ -x) = multivariateGaussian 0 S := by
  have h := multivariateGaussian_map_toEuclideanLin (μ := 0) hS (-1 : Matrix ι ι ℝ)
  rw [map_zero, transpose_neg, transpose_one, neg_mul, one_mul, mul_neg, mul_one, neg_neg] at h
  rw [← h]
  congr 1
  funext x
  apply WithLp.ofLp_injective
  simp

/-- **Anderson's inequality for Gaussian measures, along a line.** For a centred Gaussian measure
`N(0, S)`, a measurable convex set `K` symmetric under `x ↦ -x` and a vector `v`, the measure of
`{x | x + t v ∈ K}` is an even function of `t`, nonincreasing in `|t|`. -/
theorem multivariateGaussian_setOf_add_smul_mem_le {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {K : Set (EuclideanSpace ℝ ι)} (hK : MeasurableSet K) (hKc : Convex ℝ K)
    (hKs : ∀ x ∈ K, -x ∈ K) (v : EuclideanSpace ℝ ι) {s t : ℝ} (hst : |s| ≤ |t|) :
    multivariateGaussian 0 S {x | x + t • v ∈ K} ≤
      multivariateGaussian 0 S {x | x + s • v ∈ K} := by
  set g : ℝ → ℝ≥0∞ := fun u ↦ multivariateGaussian 0 S {x | x + u • v ∈ K} with hg
  have hmeas : ∀ u : ℝ, MeasurableSet {x : EuclideanSpace ℝ ι | x + u • v ∈ K} :=
    fun u ↦ measurable_add_const (u • v) hK
  have heven : ∀ u, g (-u) = g u := fun u ↦ by
    have hset : {x : EuclideanSpace ℝ ι | x + (-u) • v ∈ K} =
        (fun x ↦ -x) ⁻¹' {x | x + u • v ∈ K} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, neg_smul]
      constructor
      · intro h; simpa [neg_add_eq_sub, ← sub_eq_add_neg] using hKs _ h
      · intro h; simpa [neg_add_eq_sub, ← sub_eq_add_neg] using hKs _ h
    simp only [hg]
    rw [hset, ← Measure.map_apply measurable_neg (hmeas u), multivariateGaussian_zero_map_neg hS]
  have habs : ∀ u, g u = g |u| := fun u ↦ by
    rcases abs_choice u with h | h <;> rw [h]
    exact (heven _).symm
  change g t ≤ g s
  rw [habs t, habs s]
  rcases hst.eq_or_lt with h | h
  · rw [h]
  set τ := |t|
  set σ := |s|
  have hσ : 0 ≤ σ := abs_nonneg s
  have hτ : 0 < τ := hσ.trans_lt h
  set a := (σ + τ) / (2 * τ)
  have ha0 : 0 < a := div_pos (by linarith) (by linarith)
  have ha1 : a < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hcomb : (1 - a) * (-τ) + a * τ = σ := by
    simp only [a]; field_simp; ring
  have hsub : (1 - a) • {x : EuclideanSpace ℝ ι | x + (-τ) • v ∈ K} +
      a • {x | x + τ • v ∈ K} ⊆ {x | x + σ • v ∈ K} := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have h := hKc hx hy (sub_pos.mpr ha1).le ha0.le (by ring)
    simp only [Set.mem_ofPred_eq]
    convert h using 1
    rw [← hcomb]
    simp only [smul_add, smul_smul, add_smul]
    abel
  have hlc := multivariateGaussian_rpow_mul_rpow_le 0 S ha0 ha1 (hmeas _) (hmeas _) (hmeas _) hsub
  change g (-τ) ^ (1 - a) * g τ ^ a ≤ g σ at hlc
  rwa [heven, ← ENNReal.rpow_add_of_nonneg _ _ (sub_pos.mpr ha1).le ha0.le, sub_add_cancel,
    ENNReal.rpow_one] at hlc

end ProbabilityTheory
