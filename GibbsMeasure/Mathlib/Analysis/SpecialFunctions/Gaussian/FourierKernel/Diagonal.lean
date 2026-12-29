/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.FourierKernel
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.Ratio

/-!
# Independent coordinates of Gaussian Fourier kernels

Positive diagonal parameters factor over arbitrary finite partitions. Complex linear
terms and the exact Gaussian normalisation are retained.
-/

@[expose] public section

noncomputable section

open Complex ProbabilityTheory
open scoped NNReal

namespace Matrix

/-- A positive diagonal Gaussian Fourier kernel factors into its scalar densities. -/
theorem gaussianKernel_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (hb : ∀ i, 0 < b i) (L : ι → ℂ) (x : ι → ℝ) :
    gaussianKernel (diagonal b) L x =
      ∏ i, (((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt (b i))⁻¹ : ℝ) : ℂ) *
        Complex.exp (1 / 4 * ((L i + Complex.I * (x i : ℂ)) *
          (b i : ℂ)⁻¹ * (L i + Complex.I * (x i : ℂ)))) := by
  have hinv : (diagonal b)⁻¹ = diagonal fun i ↦ (b i)⁻¹ := by
    apply inv_eq_left_inv
    rw [diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (hb _).ne', diagonal_one]
  rw [gaussianKernel, hinv, det_diagonal,
    Real.sqrt_prod _ (fun i _ ↦ (hb i).le), diagonal_map (by simp),
    dotProduct]
  simp only [mulVec_diagonal]
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum]
  congr 1
  · rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, ← Finset.prod_inv_distrib]
  · simp only [Complex.ofReal_inv, mul_assoc]

/-- A diagonal heat kernel is the product Gaussian density with twice its heat
parameters as variances. Both sides use the zero-density convention at zero variance. -/
theorem gaussianKernel_diagonal_half_eq_prod_gaussianPDFReal
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ≥0)
    (x : ι → ℝ) :
    gaussianKernel (diagonal fun i ↦ (v i : ℝ) / 2) 0 x =
      ((∏ i, gaussianPDFReal 0 (v i) (x i) : ℝ) : ℂ) := by
  classical
  by_cases hv : ∀ i, v i ≠ 0
  · have hvpos (i) : 0 < (v i : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv i))
    rw [gaussianKernel_diagonal _ (fun i ↦ div_pos (hvpos i) two_pos), Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hconst : (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt ((v i : ℝ) / 2))⁻¹ =
        (Real.sqrt (2 * Real.pi * v i))⁻¹ := by
      rw [← mul_inv, ← Real.sqrt_mul (by positivity)]
      congr 2
      ring
    simp only [Pi.zero_apply, zero_add, gaussianPDFReal, sub_zero]
    rw [hconst]
    push_cast
    congr 1
    congr 1
    have hvC : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hvpos i).ne'
    field_simp
    ring_nf
    simp [Complex.I_sq]
  · push Not at hv
    obtain ⟨i, hi⟩ := hv
    have hdet : (diagonal fun j ↦ (v j : ℝ) / 2).det = 0 := by
      rw [det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    have hprod : (∏ j, gaussianPDFReal 0 (v j) (x j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, gaussianPDFReal])
    norm_num [gaussianKernel, hdet, hprod]


/-- Replacing variance one by one half on a selected finite set multiplies the
standard density by exactly one `sqrt 2 * exp (-x^2/2)` factor per selected coordinate. -/
theorem gaussianKernel_diagonal_quarter_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x : ι → ℝ) :
    gaussianKernel (diagonal fun i ↦ if i ∈ S then (1 / 4 : ℝ) else 1 / 2) 0 x =
      ((∏ i, gaussianPDFReal 0 1 (x i) : ℝ) : ℂ) *
        ((∏ i ∈ S, Real.sqrt 2 * Real.exp (-x i ^ 2 / 2) : ℝ) : ℂ) := by
  let v : ι → ℝ≥0 := fun i ↦ if i ∈ S then 1 / 2 else 1
  have hparam : (diagonal fun i ↦ (v i : ℝ) / 2) =
      diagonal (fun i ↦ if i ∈ S then (1 / 4 : ℝ) else 1 / 2) := by
    congr 1
    funext i
    simp only [v]
    split_ifs <;> norm_num
  have h := gaussianKernel_diagonal_half_eq_prod_gaussianPDFReal v x
  rw [hparam] at h
  refine h.trans ?_
  have hfactor (i) : gaussianPDFReal 0 (v i) (x i) =
      gaussianPDFReal 0 1 (x i) *
        (if i ∈ S then Real.sqrt 2 * Real.exp (-x i ^ 2 / 2) else 1) := by
    by_cases hi : i ∈ S
    · simp only [v, ite_eq_left hi]
      have hratio := gaussianPDFReal_half_div_one (x i)
      exact ((div_eq_iff (gaussianPDFReal_pos 0 1 (x i) one_ne_zero).ne').mp hratio).trans
        (mul_comm _ _)
    · simp only [v, ite_eq_right hi, mul_one]
  simp only [hfactor, Finset.prod_mul_distrib, Complex.ofReal_mul]
  congr 2
  rw [Finset.prod_ite_mem]
  simp only [Finset.univ_inter, Finset.prod_mul_distrib, Complex.ofReal_mul]


/-- A finite partition factors a positive diagonal Gaussian, with its exact constant
and arbitrary complex linear term. Blocks may have different sizes or be empty. -/
theorem gaussianKernel_diagonal_partition {α κ : Type*} [Fintype α] [Fintype κ]
    [DecidableEq κ] {S : α → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (g : Sigma S ≃ κ) (b : κ → ℝ) (hb : ∀ c, 0 < b c) (L : κ → ℂ) (x : κ → ℝ) :
    gaussianKernel (diagonal b) L x =
      ∏ i, gaussianKernel (diagonal fun s ↦ b (g ⟨i, s⟩))
        (fun s ↦ L (g ⟨i, s⟩)) (fun s ↦ x (g ⟨i, s⟩)) := by
  rw [gaussianKernel_diagonal b hb L x]
  simp_rw [gaussianKernel_diagonal _ (fun _ ↦ hb _) _ _]
  exact (g.prod_comp _).symm.trans (Fintype.prod_sigma _)

end Matrix
