/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The exponential of a real skew-symmetric matrix

For a real matrix `D` with `Dᵀ = -D`:

* `Matrix.exp_smul_mem_orthogonalGroup`: `exp (t D)` is orthogonal for every real `t`
  (`(exp (t D))ᵀ = exp (-t D)` and `exp (-t D) exp (t D) = exp 0 = 1`);
* `t ↦ exp (t D)` has derivative `D` at `0` (`hasDerivAt_exp_smul_const` for the row-sum norm), so
  `t⁻¹ (exp (t D) - 1) → D` entrywise as `t → 0` (`Matrix.tendsto_slope_exp_smul_apply`), and
  for bounded vectors `a ω`, `b ω`, `(⟨a, exp (t D) b⟩ - ⟨a, b⟩) / t → ⟨a, D b⟩` uniformly in `ω`
  (`Matrix.tendstoUniformly_dotProduct_slope_exp_smul`).

This is the one-parameter family of orthogonal operators `Ξ_ε = e^{εD}` of YM4/LP L826
(`YM4/LP/YM4_LP.tex`, upstream `58f1e2e`), `D` the real skew-adjoint coefficient matrix of an
antisymmetric polynomial kernel, with `Ξ_ε = 1 + εD + o(ε)`.
-/

@[expose] public section

noncomputable section

open Filter NormedSpace
open scoped Topology

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The exponential of a skew-symmetric real matrix is orthogonal.** -/
theorem exp_smul_mem_orthogonalGroup {D : Matrix ι ι ℝ} (hD : Dᵀ = -D) (t : ℝ) :
    exp (t • D) ∈ orthogonalGroup ι ℝ := by
  have hstar : star (exp (t • D)) = exp (-(t • D)) := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← exp_transpose,
      transpose_smul, hD, smul_neg]
  have hc : Commute (t • D) (-(t • D)) := (Commute.refl _).neg_right
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · rw [hstar, ← exp_add_of_commute _ _ hc.symm, neg_add_cancel, exp_zero]
  · rw [hstar, ← exp_add_of_commute _ _ hc, add_neg_cancel, exp_zero]

/-- **Entrywise, `t⁻¹ (exp (t D) - 1) → D` as `t → 0`.** -/
theorem tendsto_slope_exp_smul_apply (D : Matrix ι ι ℝ) (i j : ι) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (exp (t • D) i j - (1 : Matrix ι ι ℝ) i j)) (𝓝[≠] 0)
      (𝓝 (D i j)) := by
  have hD : HasDerivAt (fun t : ℝ ↦ exp (t • D)) D 0 := by
    let _ := Matrix.linftyOpNormedRing (n := ι) (α := ℝ)
    let _ := Matrix.linftyOpNormedAlgebra (n := ι) (α := ℝ) (R := ℝ)
    have _ : CompleteSpace (Matrix ι ι ℝ) := inferInstanceAs (CompleteSpace (ι → ι → ℝ))
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) D (0 : ℝ)
    rwa [zero_smul, exp_zero, one_mul] at h
  have h := (hasDerivAt_pi.1 (hasDerivAt_pi.1 hD i) j)
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 h
  simp only [zero_add, zero_smul, exp_zero, smul_eq_mul] at hs
  exact hs

omit [DecidableEq ι] in
/-- `|⟨a, M b⟩| ≤ c² ∑ᵢⱼ |Mᵢⱼ|` for `|aᵢ|, |bⱼ| ≤ c`. -/
theorem abs_dotProduct_mulVec_le {a b : ι → ℝ} {c : ℝ} (ha : ∀ i, |a i| ≤ c)
    (hb : ∀ j, |b j| ≤ c) (M : Matrix ι ι ℝ) :
    |a ⬝ᵥ (M *ᵥ b)| ≤ c * c * ∑ i, ∑ j, |M i j| := by
  simp only [dotProduct, mulVec]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul]
  have hc : 0 ≤ c := (abs_nonneg _).trans (ha i)
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul]
  calc |a i| * (|M i j| * |b j|) ≤ c * (|M i j| * c) := by
        gcongr
        · exact ha i
        · exact hb j
    _ = c * c * |M i j| := by ring

/-- **The first-order expansion of `⟨a, exp (t D) b⟩`, uniformly over bounded vectors.** -/
theorem tendstoUniformly_dotProduct_slope_exp_smul {Ω : Type*} {a b : Ω → ι → ℝ} {c : ℝ}
    (ha : ∀ ω i, |a ω i| ≤ c) (hb : ∀ ω i, |b ω i| ≤ c) (D : Matrix ι ι ℝ) :
    TendstoUniformly (fun t ω ↦ (a ω ⬝ᵥ (exp (t • D) *ᵥ b ω) - a ω ⬝ᵥ b ω) / t)
      (fun ω ↦ a ω ⬝ᵥ (D *ᵥ b ω)) (𝓝[≠] 0) := by
  set R : ℝ → Matrix ι ι ℝ := fun t ↦ t⁻¹ • (exp (t • D) - 1) - D with hR
  have hR0 : Tendsto (fun t ↦ ∑ i, ∑ j, |R t i j|) (𝓝[≠] 0) (𝓝 0) := by
    have h : Tendsto (fun t ↦ ∑ i, ∑ j, |R t i j|) (𝓝[≠] 0)
        (𝓝 (∑ i : ι, ∑ j : ι, |D i j - D i j|)) := by
      refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
      refine ((tendsto_slope_exp_smul_apply D i j).sub tendsto_const_nhds).abs.congr fun t ↦ ?_
      simp only [hR, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    simpa using h
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  set c' := |c| with hc'
  have hpos : 0 < ε / (c' * c' + 1) := by positivity
  filter_upwards [(Metric.tendsto_nhds.1 hR0) _ hpos] with t ht ω
  rw [Real.dist_eq, sub_zero] at ht
  rw [Real.dist_eq]
  have hid : a ω ⬝ᵥ (D *ᵥ b ω) - (a ω ⬝ᵥ (exp (t • D) *ᵥ b ω) - a ω ⬝ᵥ b ω) / t =
      -(a ω ⬝ᵥ (R t *ᵥ b ω)) := by
    simp only [hR, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, div_eq_inv_mul]
    ring
  rw [hid, abs_neg]
  have hb' := abs_dotProduct_mulVec_le (a := a ω) (b := b ω) (c := c')
    (fun i ↦ (ha ω i).trans (le_abs_self c)) (fun j ↦ (hb ω j).trans (le_abs_self c)) (R t)
  have hsum : 0 ≤ ∑ i, ∑ j, |R t i j| :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  rw [abs_of_nonneg hsum] at ht
  have hc'0 : 0 ≤ c' := abs_nonneg c
  calc |a ω ⬝ᵥ (R t *ᵥ b ω)| ≤ c' * c' * ∑ i, ∑ j, |R t i j| := hb'
    _ ≤ c' * c' * (ε / (c' * c' + 1)) := by gcongr
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [mul_self_nonneg c']

end Matrix
