/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.SchattenNorm

/-!
# Dimension-dependent comparison of Schatten norms

The power mean inequality for singular values gives
`‖T‖_p^p ≤ (dim E)^(1-p/q) ‖T‖_q^p` when `0 < p ≤ q`.
If `dim E ≤ C R^q` and `‖T‖_q^q ≤ K`, this becomes the scaled bound
`‖T‖_p^p ≤ C K R^(q-p)` for `C, K ≥ 1` and `R ≥ 0`.
For finite-rank insertions the sharper bound `‖T‖_p^p ≤ rank(T) ‖T‖^p` avoids ambient dimension.
-/

@[expose] public section

open Finset Module

namespace LinearMap

variable {𝕜 : Type*} [RCLike 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Schatten norms of different orders**: `‖T‖_p^p ≤ (dim E)^{1 - p/q} ‖T‖_q^p` for
`0 < p ≤ q` (the power mean inequality for the singular values). -/
theorem schattenNorm_rpow_le_finrank_rpow_mul (T : E →ₗ[𝕜] F) {p q : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) :
    T.schattenNorm p ^ p ≤ (finrank 𝕜 E : ℝ) ^ (1 - p / q) * T.schattenNorm q ^ p := by
  have hq : 0 < q := hp.trans_le hpq
  set D := finrank 𝕜 E
  have hD : finrank 𝕜 (range T) ≤ D := finrank_range_le T
  set σ := T.singularValues
  have hσ : ∀ i, 0 ≤ σ i := T.singularValues_nonneg
  rw [T.schattenNorm_eq_sum_range hp.ne' hD, T.schattenNorm_eq_sum_range hq.ne' hD,
    ← Real.rpow_mul (sum_nonneg fun i _ ↦ Real.rpow_nonneg (hσ i) p), inv_mul_cancel₀ hp.ne',
    Real.rpow_one, ← Real.rpow_mul (sum_nonneg fun i _ ↦ Real.rpow_nonneg (hσ i) q)]
  rcases Nat.eq_zero_or_pos D with hD0 | hD0
  · rw [hD0]
    simp only [Finset.range_zero, sum_empty, Nat.cast_zero]
    positivity
  have hDr : (0 : ℝ) < D := Nat.cast_pos.2 hD0
  -- the power mean with weights `1/D` and exponent `q/p ≥ 1`
  have hpm := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.range D) (fun _ ↦ (D : ℝ)⁻¹)
    (fun i ↦ σ i ^ p) (fun _ _ ↦ by positivity) (by simp [hDr.ne'])
    (fun i _ ↦ Real.rpow_nonneg (hσ i) p) (one_le_div_iff.2 (Or.inl ⟨hp, hpq⟩) : 1 ≤ q / p)
  simp only [← Real.rpow_mul (hσ _), mul_div_cancel₀ _ hp.ne'] at hpm
  rw [← mul_sum, ← mul_sum] at hpm
  set S := ∑ i ∈ Finset.range D, σ i ^ p
  set S' := ∑ i ∈ Finset.range D, σ i ^ q
  have hS : 0 ≤ S := sum_nonneg fun i _ ↦ Real.rpow_nonneg (hσ i) p
  have hS' : 0 ≤ S' := sum_nonneg fun i _ ↦ Real.rpow_nonneg (hσ i) q
  -- take the `p/q` power
  have h1 := Real.rpow_le_rpow (by positivity) hpm (by positivity : 0 ≤ p / q)
  rw [← Real.rpow_mul (by positivity), div_mul_div_cancel₀ hp.ne', div_self hq.ne',
    Real.rpow_one, Real.mul_rpow (by positivity) hS'] at h1
  have h2 : S = D * ((D : ℝ)⁻¹ * S) := by field_simp
  rw [h2, mul_comm q⁻¹ p, ← div_eq_mul_inv]
  calc (D : ℝ) * ((D : ℝ)⁻¹ * S) ≤ D * ((D : ℝ)⁻¹ ^ (p / q) * S' ^ (p / q)) :=
        mul_le_mul_of_nonneg_left h1 hDr.le
    _ = (D : ℝ) ^ (1 - p / q) * S' ^ (p / q) := by
        rw [Real.inv_rpow hDr.le, ← mul_assoc, Real.rpow_sub hDr, Real.rpow_one]
        simp only [div_eq_mul_inv]

/-- A dimension bound of order `R^q` and a bounded `q`-th Schatten power give the scaled
bound of order `R^(q-p)` for every `0 < p ≤ q`. -/
theorem schattenNorm_rpow_le_of_finrank_le (T : E →ₗ[𝕜] F) {p q C K R : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hC : 1 ≤ C) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (hdim : (finrank 𝕜 E : ℝ) ≤ C * R ^ q) (hT : T.schattenNorm q ^ q ≤ K) :
    T.schattenNorm p ^ p ≤ C * K * R ^ (q - p) := by
  have hq : 0 < q := hp.trans_le hpq
  have hT0 := T.schattenNorm_nonneg (p := q)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hr : 0 ≤ 1 - p / q := sub_nonneg.2 ((div_le_one hq).2 hpq)
  have hdim' : (finrank 𝕜 E : ℝ) ^ (1 - p / q) ≤ C * R ^ (q - p) := by
    calc (finrank 𝕜 E : ℝ) ^ (1 - p / q)
        ≤ (C * R ^ q) ^ (1 - p / q) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hdim hr
      _ = C ^ (1 - p / q) * R ^ (q - p) := by
          rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hR _), ← Real.rpow_mul hR]
          congr 2
          field_simp
      _ ≤ C * R ^ (q - p) := mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_one_le hC (by linarith [div_nonneg hp.le hq.le]))
          (Real.rpow_nonneg hR _)
  have hnorm : T.schattenNorm q ^ p ≤ K := by
    calc T.schattenNorm q ^ p = (T.schattenNorm q ^ q) ^ (p / q) := by
          rw [← Real.rpow_mul (T.schattenNorm_nonneg)]
          congr 1
          field_simp
      _ ≤ K ^ (p / q) := Real.rpow_le_rpow (by positivity) hT (by positivity)
      _ ≤ K := Real.rpow_le_self_of_one_le hK ((div_le_one hq).2 hpq)
  exact (T.schattenNorm_rpow_le_finrank_rpow_mul hp hpq).trans
    ((mul_le_mul hdim' hnorm (by positivity) (by positivity)).trans_eq (by ring))

/-- A Schatten power is at most the rank times the corresponding operator-norm power. -/
theorem schattenNorm_rpow_le_finrank_range_mul_norm_rpow (T : E →ₗ[𝕜] F) {p : ℝ}
    (hp : 0 < p) :
    T.schattenNorm p ^ p ≤ finrank 𝕜 (range T) * ‖T.toContinuousLinearMap‖ ^ p := by
  rw [T.schattenNorm_eq_sum_range hp.ne' le_rfl,
    ← Real.rpow_mul (sum_nonneg fun i _ ↦ Real.rpow_nonneg (T.singularValues_nonneg i) _),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]
  calc ∑ i ∈ Finset.range (finrank 𝕜 (range T)), T.singularValues i ^ p
      ≤ ∑ _i ∈ Finset.range (finrank 𝕜 (range T)), ‖T.toContinuousLinearMap‖ ^ p :=
        sum_le_sum fun i _ ↦ Real.rpow_le_rpow (T.singularValues_nonneg i)
          (T.singularValues_le_of_forall (norm_nonneg _)
            (fun x ↦ T.toContinuousLinearMap.le_opNorm x) i) hp.le
    _ = _ := by simp

end LinearMap
