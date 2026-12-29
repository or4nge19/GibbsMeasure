/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpLipschitz

/-!
# The exponential barycenter of a family of small diameter is close to every member

T. Bałaban, CMP 109 (1987) 249, (0.8), (0.10): the average `M({U_j})` of a family of group
elements close to each other is close to each of them, to first order the mean of the
logarithms. Quantitatively, in a C⋆-algebra:

* `NormedSpace.norm_exp_sub_sub_exp_sub_le`: `exp - id` is Lipschitz with constant
  `e^{max ‖a‖ ‖b‖} - 1` (the series from the second order on);
* `NormedSpace.norm_sub_le_two_mul_norm_exp_sub_exp`: hence the exponential is bi-Lipschitz on the
  ball of radius `1/4`: `‖b - a‖ ≤ 2 ‖exp b - exp a‖`;
* `NormedSpace.IsExpBarycenter.norm_coe_sub_le`: **a unitary exponential barycenter within
  `r ≤ 1/4` of a family of unitaries of diameter at most `D` is within `4 D` of every member**:
  `U_j = exp (X_j) V` with `∑ X_j = 0`, so `‖X_j‖ ≤ max_k ‖X_j - X_k‖ ≤ 2 D`.

Intended home: `Mathlib/Analysis/Normed/Algebra/Exponential.lean` (the first two) and next to the
barycenter.
-/

@[expose] public section

open Finset

namespace NormedSpace

section Lipschitz

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **`exp - id` is Lipschitz with constant `e^M - 1`**, `M = max ‖a‖ ‖b‖`: the exponential series
from the second order on. -/
theorem norm_exp_sub_sub_exp_sub_le (a b : 𝔸) :
    ‖(exp b - b) - (exp a - a)‖ ≤ (Real.exp (max ‖a‖ ‖b‖) - 1) * ‖b - a‖ := by
  set M := max ‖a‖ ‖b‖ with hM
  have hs := (hasSum_nat_add_iff' 2).2
    ((exp_series_hasSum_exp' (𝕂 := ℝ) b).sub (exp_series_hasSum_exp' (𝕂 := ℝ) a))
  have h0 : ∑ i ∈ range 2, ((i.factorial : ℝ)⁻¹ • b ^ i - (i.factorial : ℝ)⁻¹ • a ^ i) =
      b - a := by
    simp [Finset.sum_range_succ]
  rw [h0] at hs
  have hr := ((hasSum_nat_add_iff' 1).2 (exp_series_hasSum_exp' (𝕂 := ℝ) M)).mul_right ‖b - a‖
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    one_smul] at hr
  rw [← congrFun Real.exp_eq_exp_ℝ M] at hr
  have e : exp b - exp a - (b - a) = (exp b - b) - (exp a - a) := by abel
  rw [e] at hs
  refine hs.norm_le_of_bounded hr fun n ↦ ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  have h := norm_pow_succ_sub_pow_succ_le a b (n + 1)
  have hfac : ((n + 2).factorial : ℝ)⁻¹ * (n + 1 + 1) = ((n + 1).factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ (n + 1)]
    push_cast
    field_simp
  calc ((n + 2).factorial : ℝ)⁻¹ * ‖b ^ (n + 2) - a ^ (n + 2)‖
      ≤ ((n + 2).factorial : ℝ)⁻¹ * ((n + 1 + 1) * M ^ (n + 1) * ‖b - a‖) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)
    _ = ((n + 1).factorial : ℝ)⁻¹ * M ^ (n + 1) * ‖b - a‖ := by rw [← hfac]; ring
    _ = ((n + 1).factorial : ℝ)⁻¹ • M ^ (n + 1) * ‖b - a‖ := by rw [smul_eq_mul]

/-- **The exponential is bi-Lipschitz on the ball of radius `1/4`**: `‖b - a‖ ≤ 2 ‖exp b - exp a‖`
(`e^{1/4} - 1 ≤ 1/2`). -/
theorem norm_sub_le_two_mul_norm_exp_sub_exp {a b : 𝔸} (ha : ‖a‖ ≤ 1 / 4) (hb : ‖b‖ ≤ 1 / 4) :
    ‖b - a‖ ≤ 2 * ‖exp b - exp a‖ := by
  have hM : max ‖a‖ ‖b‖ ≤ 1 / 4 := max_le ha hb
  have hexp : Real.exp (max ‖a‖ ‖b‖) - 1 ≤ 1 / 2 :=
    (Real.exp_sub_one_le_two_mul (le_max_of_le_left (norm_nonneg a))
      (hM.trans (by norm_num))).trans (by linarith)
  have h := norm_exp_sub_sub_exp_sub_le a b
  have e : b - a = (exp b - exp a) - ((exp b - b) - (exp a - a)) := by abel
  have h' : ‖b - a‖ ≤ ‖exp b - exp a‖ + 1 / 2 * ‖b - a‖ := by
    calc ‖b - a‖ = ‖(exp b - exp a) - ((exp b - b) - (exp a - a))‖ := by rw [← e]
      _ ≤ ‖exp b - exp a‖ + ‖(exp b - b) - (exp a - a)‖ := norm_sub_le _ _
      _ ≤ ‖exp b - exp a‖ + 1 / 2 * ‖b - a‖ := by
          gcongr
          exact h.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
  linarith

end Lipschitz

section Barycenter

variable {A ι : Type*} [CStarAlgebra A] [Fintype ι]

/-- **A unitary barycenter of a family of small diameter is close to every member**: if `V` is a
unitary exponential barycenter within `r ≤ 1/4` of a family of unitaries any two of which are
within `D`, then every member is within `4 D` of `V`. -/
theorem IsExpBarycenter.norm_coe_sub_le {r D : ℝ} (hr : r ≤ 1 / 4) {U : ι → unitary A}
    {V : unitary A} (h : IsExpBarycenter r (fun j ↦ (U j : A)) (V : A))
    (hD : ∀ j k, ‖(U j : A) - U k‖ ≤ D) (j : ι) : ‖(U j : A) - V‖ ≤ 4 * D := by
  obtain ⟨X, hX, hUX', hsum⟩ := h
  have hUX : ∀ k, (U k : A) = exp (X k) * (V : A) := hUX'
  have hXr (k : ι) : ‖X k‖ ≤ 1 / 4 := (hX k).le.trans hr
  -- the logarithms are within `2 D` of each other
  have hdiff (k : ι) : ‖X j - X k‖ ≤ 2 * D := by
    have he : exp (X j) - exp (X k) = ((U j : A) - U k) * ((star V : unitary A) : A) := by
      rw [hUX j, hUX k, ← sub_mul, mul_assoc, Unitary.coe_star, Unitary.mul_star_self_of_mem V.2,
        mul_one]
    have hn : ‖exp (X j) - exp (X k)‖ ≤ D := by
      rw [he, CStarRing.norm_mul_coe_unitary]
      exact hD j k
    exact (norm_sub_le_two_mul_norm_exp_sub_exp (hXr k) (hXr j)).trans (by linarith)
  -- hence `X j` is within `2 D` of `0`, the mean
  have hcard : (Fintype.card ι : ℝ) * ‖X j‖ ≤ (Fintype.card ι : ℝ) * (2 * D) := by
    have e : (Fintype.card ι) • X j = ∑ k, (X j - X k) := by
      rw [Finset.sum_sub_distrib, hsum, sub_zero, Finset.sum_const, Finset.card_univ]
    calc (Fintype.card ι : ℝ) * ‖X j‖ = ‖(Fintype.card ι) • X j‖ := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      _ = ‖∑ k, (X j - X k)‖ := by rw [e]
      _ ≤ ∑ k, ‖X j - X k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : ι, 2 * D := Finset.sum_le_sum fun k _ ↦ hdiff k
      _ = (Fintype.card ι : ℝ) * (2 * D) := by simp
  have hpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨j⟩
  have hXj : ‖X j‖ ≤ 2 * D := le_of_mul_le_mul_left hcard hpos
  calc ‖(U j : A) - V‖ = ‖(exp (X j) - 1) * (V : A)‖ := by rw [hUX j, sub_mul, one_mul]
    _ = ‖exp (X j) - 1‖ := CStarRing.norm_mul_coe_unitary _ _
    _ ≤ 2 * ‖X j‖ := norm_exp_sub_one_le_two_mul ((hXr j).trans (by norm_num))
    _ ≤ 4 * D := by linarith

end Barycenter

end NormedSpace
