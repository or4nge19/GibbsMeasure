/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.Exponential
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.MassiveLatticeResolventGradient
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# The gradient of the integrated lattice heat semigroup

Integrating the `t^{-1/2}` gradient bound gives `2 sqrt(T)` for the truncated heat integral
on any finite abelian group, independently of its volume and of the coefficient Banach space.
The `ℓ²` cutoff commutator bound retains derivative supports and uses only first differences.
-/

@[expose] public section

open Finset NormedSpace MeasureTheory Set

namespace LatticeResolvent

variable {X ι E : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

/-- **The gradient of the truncated Laplace transform of the heat semigroup**: for `h > 0` and
`T ≥ 0`, `‖D_μ ∫_0^T e^{-t Δ_h} dt‖ ≤ ∫_0^T t^{-1/2} dt = 2 √T`
(`norm_latticeDerivCLM_mul_exp_le`). -/
theorem norm_latticeDerivCLM_mul_intervalIntegral_exp_le (e : ι → X) {h T : ℝ} (hh : 0 < h)
    (hT : 0 ≤ T) (μ : ι) :
    ‖latticeDerivCLM E e h μ * ∫ t in (0 : ℝ)..T, exp ((-t) • latticeLaplacianCLM E e h)‖ ≤
      2 * √T := by
  let +nondep : NormedAlgebra ℚ ((X → E) →L[ℝ] (X → E)) := .restrictScalars ℚ ℝ _
  have hc : Continuous fun t : ℝ ↦ exp ((-t) • latticeLaplacianCLM E e h) :=
    exp_continuous.comp (continuous_neg.smul continuous_const)
  have hcomm := ((ContinuousLinearMap.mul ℝ _ (latticeDerivCLM E e h μ)).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 T)).symm
  simp only [ContinuousLinearMap.mul_apply'] at hcomm
  rw [hcomm]
  have hg : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine (intervalIntegral.norm_integral_le_of_norm_le hT (ae_of_all _ fun t ht ↦ ?_) hg).trans
    (le_of_eq ?_)
  · rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
    exact norm_latticeDerivCLM_mul_exp_le e hh ht.1 μ
  · rw [integral_rpow (Or.inl (by norm_num)), show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num,
      Real.zero_rpow (by norm_num), ← Real.sqrt_eq_rpow]
    ring

/-- The heat semigroup and its truncated integral reconstruct any field, including its constant
mode. The spacing and time may be arbitrary. -/
theorem exp_add_intervalIntegral_latticeLaplacian_apply (e : ι → X) (h T : ℝ) (u : X → E) :
    exp ((-T) • latticeLaplacianCLM E e h) u +
      (∫ t in (0 : ℝ)..T, exp ((-t) • latticeLaplacianCLM E e h))
        (latticeLaplacianCLM E e h u) = u := by
  have heq := congrArg (fun A : (X → E) →L[ℝ] (X → E) ↦ A u)
    (intervalIntegral_exp_neg_smul_mul (latticeLaplacianCLM E e h) T)
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] at heq
  rw [heq, add_sub_cancel]

omit [CompleteSpace E] in
/-- The `ℓ²` cutoff commutator uses only values and first differences of the field. Keeping
the cutoff derivatives inside the sums retains their support, as needed for local heat
estimates. Translation identifies the two first-difference terms, giving the factor two. -/
theorem sqrt_sum_norm_sq_latticeLaplacianCLM_commutator_le
    (e : ι → X) (h : ℝ) (χ : X → ℝ) (u : X → E) :
    Real.sqrt (∑ x, ‖(latticeLaplacianCLM E e h (χ • u) -
        χ • latticeLaplacianCLM E e h u) x‖ ^ 2) ≤
      Real.sqrt (∑ x, (|latticeLaplacianCLM ℝ e h χ x| * ‖u x‖) ^ 2) +
        2 * ∑ μ, Real.sqrt (∑ x, (|latticeDerivCLM ℝ e h μ χ x| *
          ‖latticeDerivCLM E e h μ u x‖) ^ 2) := by
  let A : PiLp 2 (fun _ : X ↦ E) := WithLp.toLp 2
    (fun x ↦ latticeLaplacianCLM ℝ e h χ x • u x)
  let B (μ : ι) : PiLp 2 (fun _ : X ↦ E) := WithLp.toLp 2
    (fun x ↦ latticeDerivCLM ℝ e h μ χ x • latticeDerivCLM E e h μ u x)
  let C (μ : ι) : PiLp 2 (fun _ : X ↦ E) := WithLp.toLp 2
    (fun x ↦ latticeDerivCLM ℝ e h μ χ (x - e μ) •
      latticeDerivCLM E e h μ u (x - e μ))
  have heq : (WithLp.toLp 2 (latticeLaplacianCLM E e h (χ • u) -
      χ • latticeLaplacianCLM E e h u) : PiLp 2 (fun _ : X ↦ E)) =
      A - ∑ μ, (B μ + C μ) := by
    apply WithLp.ofLp_injective 2
    funext x
    simp only [WithLp.ofLp_sub, WithLp.ofLp_sum, WithLp.ofLp_add,
      Finset.sum_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply', A, B, C,
      latticeLaplacianCLM_smul_apply]
    abel
  have hC (μ : ι) : ‖C μ‖ = ‖B μ‖ := by
    simp only [PiLp.norm_eq_of_L2, C, B]
    congr 1
    exact Equiv.sum_comp (Equiv.subRight (e μ))
      (fun x ↦ ‖latticeDerivCLM ℝ e h μ χ x • latticeDerivCLM E e h μ u x‖ ^ 2)
  have hbound : ‖A - ∑ μ, (B μ + C μ)‖ ≤ ‖A‖ + 2 * ∑ μ, ‖B μ‖ := by
    calc
      _ ≤ ‖A‖ + ‖∑ μ, (B μ + C μ)‖ := norm_sub_le _ _
      _ ≤ ‖A‖ + ∑ μ, ‖B μ + C μ‖ := add_le_add le_rfl (norm_sum_le _ _)
      _ ≤ ‖A‖ + ∑ μ, (‖B μ‖ + ‖C μ‖) :=
        add_le_add le_rfl (sum_le_sum fun _ _ ↦ norm_add_le _ _)
      _ = _ := by simp_rw [hC]; rw [sum_add_distrib]; ring
  rw [← heq] at hbound
  simpa only [PiLp.norm_eq_of_L2, PiLp.toLp_apply, A, B, norm_smul, Real.norm_eq_abs]
    using hbound

end LatticeResolvent
