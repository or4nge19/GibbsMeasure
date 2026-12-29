/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletPointwise
public import Mathlib.Analysis.Matrix.Normed

/-!
# Absolute cell sums of the flat one-form Green operator

The scalar row sums use the equality between the matrix row norm and its
operator norm on bounded sources. Self-adjointness gives the column sums.
`MultiscaleDirichletPhysical` proves both physical absolute sums of the value and full
gradient. REG-X separately owes the nonflat source identification and the rs60 comparison.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.Operator ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {L : ℕ} [NeZero L]

/-- Absolute fine row and column sums over a complete source cell, at one
colour. This is the scalar extraction step of research reconstruction rs56
(3.3); the bound includes all input directions. -/
theorem exists_sum_norm_inv_multiscaleOneFormOperator_one_cell_le (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    ∃ H₀ σ ϱ₀ : ℝ, 0 < H₀ ∧ 0 < σ ∧ 1 < ϱ₀ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ₀ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      let K := multiscaleOneFormOperator (κ := Unit) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      ∀ c, layerCorner L k Ω c = c → ∀ b : BondOn univ Unit,
        let B := H₀ * layerScale L k Ω b.1.1.1 ^ 2 * Real.exp (-(σ * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω (layerCorner L k Ω b.1.1.1) c))
        (∑ j ∈ univ.filter (fun j : BondOn univ Unit ↦ layerCorner L k Ω j.1.1.1 = c),
          ‖K⁻¹ b j‖) ≤ B ∧
        (∑ j ∈ univ.filter (fun j : BondOn univ Unit ↦ layerCorner L k Ω j.1.1.1 = c),
          ‖K⁻¹ j b‖) ≤ B := by
  obtain ⟨H₀, σ, ϱ₁, hH₀, hσ, hϱ₁, HP⟩ :=
    exists_norm_inv_multiscaleOneFormOperator_one_cell_le (ι := ι) hL ha
  obtain ⟨ϱ₂, HK⟩ :=
    exists_posDef_multiscaleOneFormOperator_layerCellSumMatrix_one (ι := ι) (κ := Unit)
      (L := L) (by omega) ha
  refine ⟨H₀, σ, max ϱ₁ ϱ₂, hH₀, hσ, hϱ₁.trans_le (le_max_left _ _),
    fun n _ k Ω o hgeom ho ho' hsep c hc b ↦ ?_⟩
  let K := multiscaleOneFormOperator (κ := Unit) univ L k Ω 1
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
  have hsep' (ρ : ℝ) (hρ : ρ ≤ max ϱ₁ ϱ₂) :
      ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ρ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ) :=
    fun j hj hk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hρ (by positivity)).trans_lt (hsep j hj hk x hx y hy)
  have hP := HP n k Ω o hgeom ho ho' (hsep' _ (le_max_left _ _)) Unit
  have hKpos := HK n k Ω o hgeom ho ho' (hsep' _ (le_max_right _ _))
  have hK : K.IsHermitian := hKpos.isHermitian
  let B := H₀ * layerScale L k Ω b.1.1.1 ^ 2 * Real.exp (-(σ * layerDist
    (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω (layerCorner L k Ω b.1.1.1) c))
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hH₀.le (sq_nonneg _)) (Real.exp_pos _).le
  let row : BondOn univ Unit → ℂ := fun j ↦
    if layerCorner L k Ω j.1.1.1 = c then K⁻¹ b j else 0
  have hrow : ∑ j, ‖row j‖ ≤ B := by
    rw [← linfty_opNorm_replicateRow (ι := Unit) row, linfty_opNorm_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ hB fun f ↦ ?_
    let fC : BondOn univ Unit → ℂ := fun j ↦
      if layerCorner L k Ω j.1.1.1 = c then f j else 0
    have hs : ∀ j, fC j ≠ 0 → layerCorner L k Ω j.1.1.1 = c := by
      intro j hj
      by_contra h
      exact hj (by simp [fC, h])
    have hm (q : (ι → ZMod n) × ι) :
        ‖euclideanField (fun z ↦ fC ⟨z, Or.inl (mem_univ _)⟩) q‖ ≤ ‖f‖ := by
      simp only [euclideanField, EuclideanSpace.norm_eq, Fintype.univ_unit,
        sum_singleton, Real.sqrt_sq (norm_nonneg _)]
      dsimp only [fC]
      split_ifs
      · exact norm_le_pi_norm f ⟨(q, ()), Or.inl (mem_univ _)⟩
      · simpa only [norm_zero] using norm_nonneg f
    have hb := (hP c hc fC hs ‖f‖ hm b.1.1.1 b.1.1.2).1
    have heq : row ⬝ᵥ f = (K⁻¹ *ᵥ fC) b := by
      apply sum_congr rfl
      intro j _
      dsimp only [row, fC]
      split_ifs <;> simp
    change ‖fun _ : Unit ↦ row ⬝ᵥ f‖ ≤ B * ‖f‖
    rw [pi_norm_const, heq]
    simpa only [euclideanField, EuclideanSpace.norm_eq, Fintype.univ_unit,
      sum_singleton, Real.sqrt_sq (norm_nonneg _)] using hb
  have hr : (∑ j ∈ univ.filter (fun j : BondOn univ Unit ↦
      layerCorner L k Ω j.1.1.1 = c), ‖K⁻¹ b j‖) ≤ B := by
    simpa only [row, apply_ite norm, norm_zero, sum_filter] using hrow
  refine ⟨hr, ?_⟩
  convert hr using 1
  apply sum_congr rfl
  intro j _
  rw [← hK.inv.apply b j, norm_star]

end LatticeGauge.Multiscale
