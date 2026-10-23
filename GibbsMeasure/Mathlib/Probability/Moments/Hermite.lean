/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Moments.JointCumulant

/-!
# Scaled Hermite polynomials and exponential moments

This file defines the variance-scaled Hermite polynomial by its finite Leibniz expansion and
proves its exponential generating identity. It also commutes this polynomial insertion with a
bounded one-dimensional moment-generating integral.
-/

@[expose] public noncomputable section

open MeasureTheory Finset

namespace ProbabilityTheory

/-- The variance-scaled Hermite polynomial `Hₙ(x; v)`, normalized by
`∂ₜⁿ exp (t x - v t² / 2)|ₜ₌₀ = Hₙ(x; v)`. The finite sum makes its polynomial
dependence on `x` manifest without choosing a separate polynomial carrier. -/
def scaledHermite (n : ℕ) (v x : ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
    iteratedDeriv i (fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2)) 0 * x ^ (n - i)

/-- The defining exponential generating identity for the variance-scaled Hermite polynomial. -/
theorem scaledHermite_eq_iteratedDeriv (n : ℕ) (v x : ℝ) :
    scaledHermite n v x =
      iteratedDeriv n (fun t : ℝ ↦ Real.exp (t * x - v * t ^ 2 / 2)) 0 := by
  let q : ℝ → ℝ := fun t ↦ Real.exp (-v * t ^ 2 / 2)
  let e : ℝ → ℝ := fun t ↦ Real.exp (x * t)
  have hq : ContDiffAt ℝ n q 0 := by fun_prop
  have he : ContDiffAt ℝ n e 0 := by fun_prop
  rw [show (fun t : ℝ ↦ Real.exp (t * x - v * t ^ 2 / 2)) = q * e by
    funext t
    simp only [Pi.mul_apply, q, e, ← Real.exp_add]
    congr 1
    ring]
  rw [iteratedDeriv_mul hq he]
  simp only [scaledHermite, q, e, iteratedDeriv_exp_const_mul, mul_zero, Real.exp_zero, mul_one]

/-- The scaled Hermite polynomial is continuous in its field variable. -/
theorem continuous_scaledHermite (n : ℕ) (v : ℝ) : Continuous (scaledHermite n v) := by
  unfold scaledHermite
  fun_prop

/-- A scaled Hermite polynomial of a bounded measurable random variable is integrable on a
finite measure space. -/
theorem integrable_scaledHermite {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} {C : ℝ} (hX : AEStronglyMeasurable X μ)
    (hC : ∀ ω, |X ω| ≤ C) (n : ℕ) (v : ℝ) :
    Integrable (fun ω ↦ scaledHermite n v (X ω)) μ := by
  unfold scaledHermite
  refine integrable_finsetSum _ fun i _ ↦ ?_
  apply Integrable.const_mul
  refine Integrable.of_bound (hX.pow (n - i)) (|C| ^ (n - i))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((hC ω).trans (le_abs_self C)) _

/-- **Hermite insertion by differentiation under the integral.** For bounded measurable `X` and
`G` on a finite measure space, inserting `Hₙ(X; v)` is the `n`-th derivative at zero of the
quadratically compensated moment-generating integral. -/
theorem integral_scaledHermite_mul_eq_iteratedDeriv {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X G : Ω → ℝ} {C K : ℝ}
    (hX : AEStronglyMeasurable X μ) (hC : ∀ ω, |X ω| ≤ C)
    (hG : AEStronglyMeasurable G μ) (hK : ∀ ω, ‖G ω‖ ≤ K) (n : ℕ) (v : ℝ) :
    ∫ ω, scaledHermite n v (X ω) * G ω ∂μ =
      iteratedDeriv n (fun t : ℝ ↦
        Real.exp (-v * t ^ 2 / 2) * ∫ ω, Real.exp (t * X ω) * G ω ∂μ) 0 := by
  let L : Ω → ℝ →L[ℝ] ℝ := fun ω ↦ X ω • ContinuousLinearMap.id ℝ ℝ
  have hLm : AEStronglyMeasurable L μ := hX.smul_const _
  have hLC (ω : Ω) : ‖L ω‖ ≤ C := by
    refine (norm_smul_le (X ω) (ContinuousLinearMap.id ℝ ℝ)).trans ?_
    rw [Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hC ω)
  let M : ℝ → ℝ := fun t ↦ ∫ ω, Real.exp (L ω t) * G ω ∂μ
  have hM : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) M :=
    contDiff_integral_exp_mul hLm hLC hG hK
  have hMeq : M = fun t ↦ ∫ ω, Real.exp (t * X ω) * G ω ∂μ := by
    funext t
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [L, mul_comm]
  have hderiv (k : ℕ) : iteratedDeriv k M 0 = ∫ ω, X ω ^ k * G ω ∂μ := by
    have h := iteratedFDeriv_integral_exp_mul (ν := μ) (φ := L) (C := C)
      hLm hLC k (G := G) hG (K := K) hK 0 (fun _ ↦ (1 : ℝ))
    rw [iteratedDeriv_eq_iteratedFDeriv]
    change iteratedFDeriv ℝ k (fun t ↦ ∫ ω, Real.exp (L ω t) * G ω ∂μ) 0
      (fun _ ↦ (1 : ℝ)) = _
    rw [h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [L]
  have hq : ContDiffAt ℝ n (fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2)) 0 := by fun_prop
  have hint (k : ℕ) : Integrable (fun ω ↦ X ω ^ k * G ω) μ := by
    refine Integrable.of_bound ((hX.pow k).mul hG) (|C| ^ k * |K|)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hXC : ‖X ω‖ ≤ |C| := by
      rw [Real.norm_eq_abs]
      exact (hC ω).trans (le_abs_self C)
    have hGK : ‖G ω‖ ≤ |K| := (hK ω).trans (le_abs_self K)
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hXC k) hGK (norm_nonneg _)
      (pow_nonneg (abs_nonneg C) k)
  have hrewrite : (fun ω ↦ scaledHermite n v (X ω) * G ω) = fun ω ↦
      ∑ i ∈ range (n + 1), ((n.choose i : ℝ) *
        iteratedDeriv i (fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2)) 0) *
          (X ω ^ (n - i) * G ω) := by
    funext ω
    simp only [scaledHermite, sum_mul]
    apply sum_congr rfl
    intro i hi
    ring
  rw [hrewrite, integral_finsetSum _ fun i _ ↦ (hint (n - i)).const_mul _]
  simp_rw [integral_const_mul]
  have houter : (fun t : ℝ ↦
      Real.exp (-v * t ^ 2 / 2) * ∫ ω, Real.exp (t * X ω) * G ω ∂μ) =
      fun t ↦ Real.exp (-v * t ^ 2 / 2) * M t := by
    funext t
    rw [hMeq]
  rw [houter]
  change _ = iteratedDeriv n ((fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2)) * M) 0
  rw [iteratedDeriv_mul hq (hM.contDiffAt.of_le (by simp))]
  apply sum_congr rfl
  intro i hi
  rw [hderiv]

/-- **One-source Wick identity.** Under a probability law, if `Φ` is the quadratically
compensated moment-generating function, then the expectation of the scaled and centred Hermite
observable is the corresponding centred derivative of `Φ` at zero. -/
theorem integral_inv_pow_mul_scaledHermite_sub_eq_iteratedDeriv
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {C : ℝ} (hX : AEStronglyMeasurable X μ) (hC : ∀ ω, |X ω| ≤ C)
    (n : ℕ) (v e c : ℝ) (Φ : ℝ → ℝ)
    (hΦ : (fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2) *
      ∫ ω, Real.exp (t * X ω) ∂μ) = Φ) :
    ∫ ω, e⁻¹ ^ n * scaledHermite n v (X ω) - c ∂μ =
      e⁻¹ ^ n * iteratedDeriv n Φ 0 - c := by
  have hH := integrable_scaledHermite hX hC n v
  have hcore := integral_scaledHermite_mul_eq_iteratedDeriv hX hC
    (G := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (K := 1) (fun _ ↦ by simp) n v
  have hcore' : (∫ ω, scaledHermite n v (X ω) ∂μ) =
      iteratedDeriv n (fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2) *
        ∫ ω, Real.exp (t * X ω) ∂μ) 0 := by
    simpa using hcore
  rw [integral_sub (hH.const_mul _) (integrable_const c), integral_const, probReal_univ,
    one_smul, integral_const_mul, hcore', hΦ]

end ProbabilityTheory
