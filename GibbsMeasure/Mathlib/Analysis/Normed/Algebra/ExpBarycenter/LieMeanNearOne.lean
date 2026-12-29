/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMeanSecondOrder
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogNearOne
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMeanMatrix

/-!
# The exponential mean of a family near `1`: its logarithm, and the mean in `sl(n, ℂ)`

* `NormedSpace.exists_norm_localLog_lieExpMean_top_le_two_mul_of_norm_sub_one_le`: in a complex
  Banach algebra with `‖1‖ = 1`, there are `C ≥ 0` and `ρ > 0` such that a family `F` with
  every `‖Fⱼ - 1‖ ≤ σ` and `σ < ρ` lies in the domain of the mean at `⊤`, and its mean
  `a = lieExpMean ⊤ F` has `exp (log a) = a`, `‖log a - |ι|⁻¹ ∑ⱼ log Fⱼ‖ ≤ C σ²` and
  `‖log a‖ ≤ 2 σ`;
* `Matrix.exists_mem_lieExpMeanDomain_sl_and_lieExpMean_sl_eq_top`: there is `ρ > 0` such that a
  family of complex matrices of determinant `1` within `ρ` of `1` lies in the domain of the mean
  in `sl(n, ℂ)`, and that mean is the mean at `⊤`; no hypothesis on the dimension `n`.

The constants depend on the index type and on the algebra (the matrix size) only.
-/

@[expose] public section

open Finset

namespace NormedSpace

variable {B ι : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B]
  [Fintype ι]

/-- **The logarithm of the mean of a family near `1`, on the genuine branch**: there are `C ≥ 0`
and `ρ > 0` such that if every `‖Fⱼ - 1‖ ≤ σ` with `σ < ρ`, the family lies in the domain
`lieExpMeanDomain ⊤` of the mean, the mean `a = lieExpMean ⊤ F` has `exp (log a) = a`, its
logarithm is the average of the logarithms `log Fⱼ` up to `C σ²`, and `‖log a‖ ≤ 2 σ`. The
logarithms `log Fⱼ` have norm at most `(3/2) σ` (`exists_ball_norm_localLog_le_one_add`) and part
(a) of `exists_norm_localLog_lieExpMean_top_exp_sub_average_le_sq_and_le_two_mul` applies to
them; the smallness absorbs the remainder, `(3/2) σ + C₁ (3/2)² σ² ≤ 2 σ`. The constants are
existential and depend on `ι` and `B` only. -/
theorem exists_norm_localLog_lieExpMean_top_le_two_mul_of_norm_sub_one_le [Nonempty ι] :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ σ : ℝ, σ < ρ → ∀ F : ι → B, (∀ j, ‖F j - 1‖ ≤ σ) →
      F ∈ lieExpMeanDomain (⊤ : Submodule ℂ B) ∧
      exp (localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) F)) =
          lieExpMean (⊤ : Submodule ℂ B) F ∧
        ‖localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) F) -
          (Fintype.card ι : ℂ)⁻¹ • ∑ j, localLog ℂ B (F j)‖ ≤ C * σ ^ 2 ∧
        ‖localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) F)‖ ≤ 2 * σ := by
  obtain ⟨C₁, r, hC₁, hr, h, -⟩ :=
    exists_norm_localLog_lieExpMean_top_exp_sub_average_le_sq_and_le_two_mul (B := B) (ι := ι)
  obtain ⟨δ, hδ, hlog⟩ := exists_ball_norm_localLog_le_one_add ℂ B (ε := 1 / 2) (by norm_num)
  have hC : 0 < 5 * C₁ + 1 := by linarith
  refine ⟨9 / 4 * C₁, min (min δ (r / 2)) (1 / (5 * C₁ + 1)), by positivity,
    lt_min (lt_min hδ (by linarith)) (one_div_pos.2 hC), fun σ hσ F hF ↦ ?_⟩
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hσ0 : 0 ≤ σ := (norm_nonneg _).trans (hF j₀)
  have hσδ : σ < δ := hσ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hσr : σ < r / 2 := hσ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hσC : σ < 1 / (5 * C₁ + 1) := hσ.trans_le (min_le_right _ _)
  obtain ⟨Y, hYdef⟩ : ∃ Y : ι → B, Y = fun j ↦ localLog ℂ B (F j) := ⟨_, rfl⟩
  have hY (j : ι) : exp (Y j) = F j ∧ ‖Y j‖ ≤ (1 + 1 / 2) * ‖F j - 1‖ := by
    rw [hYdef]
    exact hlog (F j) ((hF j).trans_lt hσδ)
  have hYn : ‖Y‖ ≤ 3 / 2 * σ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
    have h1 := (hY j).2
    have h2 := hF j
    linarith
  have hFY : F = fun j ↦ exp (Y j) := funext fun j ↦ ((hY j).1).symm
  obtain ⟨hdomY, hexp, hrem⟩ := h Y (hYn.trans_lt (by linarith))
  rw [← hFY] at hdomY hexp hrem
  have hsum : ∑ j, Y j = ∑ j, localLog ℂ B (F j) := by
    rw [hYdef]
  rw [hsum] at hrem
  have hY2 : ‖Y‖ ^ 2 ≤ (3 / 2 * σ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hYn 2
  have hrem' : ‖localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) F) -
      (Fintype.card ι : ℂ)⁻¹ • ∑ j, localLog ℂ B (F j)‖ ≤ 9 / 4 * C₁ * σ ^ 2 := by
    calc _ ≤ C₁ * ‖Y‖ ^ 2 := hrem
      _ ≤ C₁ * (3 / 2 * σ) ^ 2 := mul_le_mul_of_nonneg_left hY2 hC₁
      _ = 9 / 4 * C₁ * σ ^ 2 := by ring
  refine ⟨hdomY, hexp, hrem', ?_⟩
  have hav : ‖(Fintype.card ι : ℂ)⁻¹ • ∑ j, localLog ℂ B (F j)‖ ≤ 3 / 2 * σ := by
    rw [← hsum]
    exact (norm_complex_inv_card_smul_sum_le Y).trans hYn
  have hCσ : (5 * C₁ + 1) * σ ≤ 1 := by
    rw [lt_div_iff₀ hC] at hσC
    linarith
  have hC5 : C₁ * σ ≤ 1 / 5 := by nlinarith
  have hsq : 9 / 4 * C₁ * σ ^ 2 ≤ σ / 2 := by
    have h2 := mul_le_mul_of_nonneg_right hC5 hσ0
    nlinarith
  calc ‖localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) F)‖
      = ‖(localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) F) -
          (Fintype.card ι : ℂ)⁻¹ • ∑ j, localLog ℂ B (F j)) +
            (Fintype.card ι : ℂ)⁻¹ • ∑ j, localLog ℂ B (F j)‖ := by
        rw [sub_add_cancel]
    _ ≤ 9 / 4 * C₁ * σ ^ 2 + 3 / 2 * σ := (norm_add_le _ _).trans (add_le_add hrem' hav)
    _ ≤ 2 * σ := by linarith

end NormedSpace

namespace Matrix

open scoped Matrix.Norms.L2Operator
open Filter Topology NormedSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- **Near `1` the mean in `sl(n, ℂ)` of a family of determinant `1` is defined and is the mean
at `⊤`**: there is `ρ > 0` such that every family of complex matrices of determinant `1` within
`ρ` of `1` lies in the domain of the mean in `sl(n, ℂ)`, and that mean is the mean at `⊤`. No
hypothesis on the dimension `n` (`eventually_mem_lieExpMeanDomain_sl`,
`eventually_lieExpMean_sl_eq_lieExpMean_top`, `NormedSpace.exists_isExpBarycenter`); `ρ`
depends on `ι` and `n` only. -/
theorem exists_mem_lieExpMeanDomain_sl_and_lieExpMean_sl_eq_top [Nonempty ι] :
    ∃ ρ > 0, ∀ F : ι → Matrix n n ℂ, (∀ j, (F j).det = 1) → (∀ j, ‖F j - 1‖ < ρ) →
      F ∈ lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule ∧
        lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule F =
          lieExpMean (⊤ : Submodule ℂ (Matrix n n ℂ)) F := by
  obtain ⟨r, htop, hr⟩ := ((eventually_lieExpMean_sl_eq_lieExpMean_top (n := n)
    (ι := ι)).and self_mem_nhdsWithin).exists
  obtain ⟨δ, hδ, hex⟩ := exists_isExpBarycenter ℂ (A := Matrix n n ℂ) (ι := ι) hr
  obtain ⟨ρ₁, hρ₁, hdom⟩ := Metric.eventually_nhds_iff.1
    (eventually_mem_lieExpMeanDomain_sl (n := n) (ι := ι) 1)
  refine ⟨min δ ρ₁, lt_min hδ hρ₁, fun F hdet hF ↦ ⟨hdom (y := F) ?_ hdet, ?_⟩⟩
  · rw [dist_pi_lt_iff hρ₁]
    intro j
    change dist (F j) 1 < ρ₁
    rw [dist_eq_norm]
    exact (hF j).trans_le (min_le_right _ _)
  · obtain ⟨V, -, hV⟩ := hex F 1 fun j ↦ by
      simpa using (hF j).trans_le (min_le_left _ _)
    exact htop F V hdet hV

end Matrix
