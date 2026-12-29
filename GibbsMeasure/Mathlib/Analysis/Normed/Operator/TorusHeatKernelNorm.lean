/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.TorusHeatKernel

/-!
# Pointwise estimates for the torus heat operators

The heat semigroup and its time integral act by the existing torus kernels on arbitrary real
Banach coefficients. Their row estimates therefore apply to vector fields without a factor
depending on the coefficient dimension. The support of each input is retained in the bounds.
-/

@[expose] public section

open Finset NormedSpace

namespace LatticeResolvent

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The integrated unit-spacing heat operator acts by the truncated heat kernel, including
its constant mode, for arbitrary truncation time. -/
theorem intervalIntegral_exp_neg_smul_latticeLaplacianCLM_apply
    (T : ℝ) (f : (ι → ZMod n) → E) (x : ι → ZMod n) :
    (∫ t in (0 : ℝ)..T, exp ((-t) • latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1)) f x =
      ∑ z, truncatedHeatKernel n T (z - x) • f z := by
  have hc : Continuous fun t : ℝ ↦
      exp ((-t) • latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1) :=
    by
      let +nondep : NormedAlgebra ℚ (((ι → ZMod n) → E) →L[ℝ] ((ι → ZMod n) → E)) :=
        .restrictScalars ℚ ℝ _
      exact exp_continuous.comp (continuous_neg.smul continuous_const)
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 T)]
  have hev := ContinuousLinearMap.intervalIntegral_comp_comm
    (ContinuousLinearMap.proj x : ((ι → ZMod n) → E) →L[ℝ] E)
    ((hc.clm_apply (continuous_const (y := f))).intervalIntegrable (μ := MeasureTheory.volume) 0 T)
  change (∫ t in (0 : ℝ)..T,
    exp ((-t) • latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1) f) x = _
  simp only [ContinuousLinearMap.proj_apply] at hev
  rw [← hev]
  have heq (t : ℝ) : exp ((-t) • latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1) f x =
      ∑ z, torusHeatKernel n t (z - x) • f z := by
    rw [exp_neg_smul_latticeLaplacianCLM_apply]
    simp only [one_pow, inv_one, mul_one]
    simpa using (Equiv.sum_comp (Equiv.addLeft x)
      (fun z ↦ torusHeatKernel n t (z - x) • f z))
  simp_rw [heq]
  rw [intervalIntegral.integral_finsetSum
    (f := fun z t ↦ torusHeatKernel n t (z - x) • f z) (s := univ) fun z _ ↦
    ((continuous_torusHeatKernel (z - x)).smul
      (continuous_const (y := f z))).intervalIntegrable 0 T]
  exact sum_congr rfl fun z _ ↦
    intervalIntegral.integral_smul_const (fun t ↦ torusHeatKernel n t (z - x)) (f z)

/-- A forward difference acts on the row of the integrated heat kernel. The input is never
differentiated, so this identity also applies to discontinuous cutoffs. -/
theorem latticeDerivCLM_intervalIntegral_exp_apply
    (T : ℝ) (f : (ι → ZMod n) → E) (x : ι → ZMod n) (μ : ι) :
    latticeDerivCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 μ
        ((∫ t in (0 : ℝ)..T,
          exp ((-t) • latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1)) f) x =
      ∑ z, (truncatedHeatKernel n T (z - x - Pi.single μ 1) -
        truncatedHeatKernel n T (z - x)) • f z := by
  rw [latticeDerivCLM_apply, inv_one, one_smul,
    intervalIntegral_exp_neg_smul_latticeLaplacianCLM_apply,
    intervalIntegral_exp_neg_smul_latticeLaplacianCLM_apply, ← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  rw [sub_smul]
  congr 3
  abel

/-- A forward output difference of the heat semigroup is convolution with the differenced
kernel. No input difference is required. -/
theorem latticeDerivCLM_exp_apply
    (t : ℝ) (f : (ι → ZMod n) → E) (x : ι → ZMod n) (μ : ι) :
    latticeDerivCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 μ
        (exp ((-t) • latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1) f) x =
      ∑ z, (torusHeatKernel n t (z - x - Pi.single μ 1) -
        torusHeatKernel n t (z - x)) • f z := by
  have heq (y : ι → ZMod n) :
      exp ((-t) • latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1) f y =
        ∑ z, torusHeatKernel n t (z - y) • f z := by
    rw [exp_neg_smul_latticeLaplacianCLM_apply]
    simp only [one_pow, inv_one, mul_one]
    simpa using (Equiv.sum_comp (Equiv.addLeft y)
      (fun z ↦ torusHeatKernel n t (z - y) • f z))
  rw [latticeDerivCLM_apply, inv_one, one_smul, heq, heq, ← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  rw [sub_smul]
  congr 3
  abel

/-- The heat operator at time `m²` maps `ℓ²` fields to point values with the scale factor
`sqrt(5^d / m^d)`, independently of the Banach coefficient space. -/
theorem norm_exp_latticeLaplacianCLM_apply_le_sqrt_sum
    {m : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n) (f : (ι → ZMod n) → E) (x : ι → ZMod n) :
    ‖exp ((-(m ^ 2)) • latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1) f x‖ ≤
      Real.sqrt (5 ^ Fintype.card ι / m ^ Fintype.card ι) *
        Real.sqrt (∑ z, ‖f z‖ ^ 2) := by
  rw [exp_neg_smul_latticeLaplacianCLM_apply]
  simp only [one_pow, inv_one, mul_one]
  calc
    ‖∑ z, torusHeatKernel n (m ^ 2) z • f (x + z)‖ ≤
        ∑ z, |torusHeatKernel n (m ^ 2) z| * ‖f (x + z)‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_sum_le univ
        (fun z ↦ torusHeatKernel n (m ^ 2) z • f (x + z))
    _ ≤ Real.sqrt (∑ z, torusHeatKernel n (m ^ 2) z ^ 2) *
        Real.sqrt (∑ z, ‖f (x + z)‖ ^ 2) := by
      simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt univ
        (fun z ↦ |torusHeatKernel n (m ^ 2) z|) (fun z ↦ ‖f (x + z)‖)
    _ ≤ _ := by
      have hsum : ∑ z, ‖f (x + z)‖ ^ 2 = ∑ z, ‖f z‖ ^ 2 :=
        Equiv.sum_comp (Equiv.addLeft x) (fun z ↦ ‖f z‖ ^ 2)
      rw [hsum]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sum_torusHeatKernel_sq_le hm hmn))
        (Real.sqrt_nonneg _)

/-- The output gradient of the heat operator at time `m²` has the additional inverse scale
in its `ℓ²` to pointwise bound. -/
theorem norm_latticeDerivCLM_exp_apply_le_sqrt_sum
    {m : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n) (f : (ι → ZMod n) → E)
    (x : ι → ZMod n) (μ : ι) :
    ‖latticeDerivCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 μ
        (exp ((-(m ^ 2)) • latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1) f) x‖ ≤
      Real.sqrt (15 * 20 ^ Fintype.card ι / m ^ (Fintype.card ι + 2)) *
        Real.sqrt (∑ z, ‖f z‖ ^ 2) := by
  rw [latticeDerivCLM_exp_apply]
  let K := fun z : ι → ZMod n ↦ torusHeatKernel n (m ^ 2) (z - Pi.single μ 1) -
    torusHeatKernel n (m ^ 2) z
  have hrow : ∑ z, K (z - x) ^ 2 ≤
      15 * 20 ^ Fintype.card ι / m ^ (Fintype.card ι + 2) := by
    rw [← Equiv.sum_comp (Equiv.addLeft x) (fun z ↦ K (z - x) ^ 2)]
    simpa [K] using sum_torusHeatKernel_sub_sq_le hm hmn μ
  calc
    ‖∑ z, K (z - x) • f z‖ ≤ ∑ z, |K (z - x)| * ‖f z‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using
        norm_sum_le univ (fun z ↦ K (z - x) • f z)
    _ ≤ Real.sqrt (∑ z, K (z - x) ^ 2) * Real.sqrt (∑ z, ‖f z‖ ^ 2) := by
      simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt univ
        (fun z ↦ |K (z - x)|) (fun z ↦ ‖f z‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrow) (Real.sqrt_nonneg _)

/-- The truncated heat operator maps a field bounded by `F` to one bounded by `T * F`.
This uses its exact mass and includes the constant mode. -/
theorem norm_intervalIntegral_exp_apply_le
    {T F : ℝ} (hT : 0 ≤ T) (f : (ι → ZMod n) → E) (hf : ∀ z, ‖f z‖ ≤ F)
    (x : ι → ZMod n) :
    ‖(∫ t in (0 : ℝ)..T,
        exp ((-t) • latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1)) f x‖ ≤ T * F := by
  rw [intervalIntegral_exp_neg_smul_latticeLaplacianCLM_apply]
  have hmass : ∑ z, truncatedHeatKernel n T (z - x) = T := by
    rw [← Equiv.sum_comp (Equiv.addLeft x)
      (fun z ↦ truncatedHeatKernel n T (z - x))]
    simpa using sum_truncatedHeatKernel (n := n) (ι := ι) T
  calc
    ‖∑ z, truncatedHeatKernel n T (z - x) • f z‖ ≤
        ∑ z, truncatedHeatKernel n T (z - x) * ‖f z‖ := by
      simpa only [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (truncatedHeatKernel_nonneg hT _)] using
        norm_sum_le univ (fun z ↦ truncatedHeatKernel n T (z - x) • f z)
    _ ≤ ∑ z, truncatedHeatKernel n T (z - x) * F :=
      sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hf z) (truncatedHeatKernel_nonneg hT _)
    _ = T * F := by rw [← sum_mul, hmass]

/-- The truncated heat operator gains one scale in its output gradient without
differentiating the bounded input. -/
theorem norm_latticeDerivCLM_intervalIntegral_exp_apply_le
    {T F : ℝ} (hT : 0 ≤ T) (f : (ι → ZMod n) → E) (hf : ∀ z, ‖f z‖ ≤ F)
    (x : ι → ZMod n) (μ : ι) :
    ‖latticeDerivCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 μ
        ((∫ t in (0 : ℝ)..T,
          exp ((-t) • latticeLaplacianCLM E
            (Pi.single · 1 : ι → ι → ZMod n) 1)) f) x‖ ≤
      2 * Real.sqrt T * F := by
  rw [latticeDerivCLM_intervalIntegral_exp_apply]
  let K := fun z : ι → ZMod n ↦ truncatedHeatKernel n T (z - Pi.single μ 1) -
    truncatedHeatKernel n T z
  have hrow : ∑ z, |K (z - x)| ≤ 2 * Real.sqrt T := by
    rw [← Equiv.sum_comp (Equiv.addLeft x) (fun z ↦ |K (z - x)|)]
    simpa [K] using sum_abs_truncatedHeatKernel_sub_le (n := n) hT μ
  have hF : 0 ≤ F := (norm_nonneg (f 0)).trans (hf 0)
  calc
    ‖∑ z, K (z - x) • f z‖ ≤ ∑ z, |K (z - x)| * ‖f z‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using
        norm_sum_le univ (fun z ↦ K (z - x) • f z)
    _ ≤ ∑ z, |K (z - x)| * F :=
      sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hf z) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hrow hF

end LatticeResolvent
