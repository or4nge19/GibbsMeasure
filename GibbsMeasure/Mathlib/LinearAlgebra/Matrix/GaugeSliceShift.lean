/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaugeCoerciveWeak

/-!
# A gauge slice moved to another space of gauge directions

Let `X : Λ → V` be the derivative of the gauge directions, `C : V → P` a curvature and
`Q : V → B` an averaging with weights `W ≥ 0`, as in
`Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect`. Suppose a set `N'` of gauge functions has a
slice,

  `∀ A, ∃ μ ∈ N', ‖A - X μ‖²_Γ ≤ c_P (‖C (A - X μ)‖² + ∑ W ‖Q (A - X μ)‖²)`,

a Poincaré inequality `‖μ‖²_{Γ₂} ≤ c_N ‖X μ‖²_Γ` and small defects `‖C X μ‖² ≤ e ‖μ‖²_{Γ₂}`,
`∑ W ‖Q X μ‖² ≤ e' ‖μ‖²_{Γ₂}` on `N'`, with `t = 4 c_P (e + e') c_N ≤ 1/2`, and that every
`μ ∈ N'` is moved into a second set `N` by a gauge function `w`, `μ - w ∈ N`, with
`‖X w‖²_Γ ≤ η ‖μ‖²_{Γ₂}`. Then `N` has the weak slice

  `∀ A, ∃ μ ∈ N, ‖A - X μ‖²_Γ ≤ K (‖C A‖² + ∑ W ‖Q A‖²) + δ ‖A‖²_Γ`,

`K = 4 (2 + 4 η c_N) c_P`, `δ = 2 (2 + 4 η c_N) t + 4 η c_N`
(`exists_mem_sum_mul_norm_sub_mulVec_sq_le_weak_of_shift`): the hypothesis `hweak` of
`Matrix.exists_mem_sum_mul_norm_sub_mulVec_sq_le_of_weak`, which returns a slice of `N` once the
defects of `N` itself are small.

In the application `N'` is the kernel of one averaging of the cells, `N` the kernel of a second
averaging close to it on every cell, and `w` a right inverse of the second averaging applied to
the averages of `μ`: the slice is moved from the first averaging to the second without a bound of
`μ` by the energies of the slice element, which the weak form does not need.
-/

@[expose] public section

open Finset

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {V Λ P B : Type*} [Fintype V] [Fintype Λ] [Fintype P]
  [Fintype B]

/-- **A weak slice of `N` from a slice of `N'` and a shift of `N'` into `N`**: if `N'` has a
slice with the constant `c_P`, a Poincaré inequality with `c_N`, defects `e`, `e'` of the
curvature and of the averages with `4 c_P (e + e') c_N ≤ 1/2`, and every `μ ∈ N'` has `w` with
`μ - w ∈ N` and `‖X w‖²_Γ ≤ η ‖μ‖²_{Γ₂}`, then every `A` has `μ ∈ N` with
`‖A - X μ‖²_Γ ≤ 4 (2 + 4 η c_N) c_P (‖C A‖² + ∑ W ‖Q A‖²) + δ ‖A‖²_Γ`,
`δ = 2 (2 + 4 η c_N) (4 c_P (e + e') c_N) + 4 η c_N`. -/
theorem exists_mem_sum_mul_norm_sub_mulVec_sq_le_weak_of_shift (X : Matrix V Λ 𝕜)
    (C : Matrix P V 𝕜) (Q : Matrix B V 𝕜) (W : B → ℝ) (hW : ∀ b, 0 ≤ W b) (Γ : V → ℝ)
    (hΓ : ∀ v, 0 ≤ Γ v) (Γ₂ : Λ → ℝ) (N N' : Set (Λ → 𝕜)) {cP cN e e' η : ℝ}
    (hcP : 0 ≤ cP) (hcN : 0 ≤ cN) (he : 0 ≤ e) (he' : 0 ≤ e') (hη : 0 ≤ η)
    (hP' : ∀ A, ∃ μ ∈ N', ∑ v, Γ v * ‖(A - X *ᵥ μ) v‖ ^ 2 ≤
      cP * (∑ p, ‖(C *ᵥ (A - X *ᵥ μ)) p‖ ^ 2 + ∑ b, W b * ‖(Q *ᵥ (A - X *ᵥ μ)) b‖ ^ 2))
    (hpoinc : ∀ μ ∈ N', ∑ x, Γ₂ x * ‖μ x‖ ^ 2 ≤ cN * ∑ v, Γ v * ‖(X *ᵥ μ) v‖ ^ 2)
    (hCX : ∀ μ ∈ N', ∑ p, ‖(C *ᵥ (X *ᵥ μ)) p‖ ^ 2 ≤ e * ∑ x, Γ₂ x * ‖μ x‖ ^ 2)
    (hQX : ∀ μ ∈ N', ∑ b, W b * ‖(Q *ᵥ (X *ᵥ μ)) b‖ ^ 2 ≤ e' * ∑ x, Γ₂ x * ‖μ x‖ ^ 2)
    (hshift : ∀ μ ∈ N', ∃ w, μ - w ∈ N ∧
      ∑ v, Γ v * ‖(X *ᵥ w) v‖ ^ 2 ≤ η * ∑ x, Γ₂ x * ‖μ x‖ ^ 2)
    (hsmall : 4 * cP * (e + e') * cN ≤ 1 / 2) (A : V → 𝕜) :
    ∃ μ ∈ N, ∑ v, Γ v * ‖(A - X *ᵥ μ) v‖ ^ 2 ≤
      4 * (2 + 4 * η * cN) * cP * (∑ p, ‖(C *ᵥ A) p‖ ^ 2 + ∑ b, W b * ‖(Q *ᵥ A) b‖ ^ 2) +
        (2 * (2 + 4 * η * cN) * (4 * cP * (e + e') * cN) + 4 * η * cN) *
          ∑ v, Γ v * ‖A v‖ ^ 2 := by
  obtain ⟨μ', hμ', hP⟩ := hP' A
  obtain ⟨w, hw, hXw⟩ := hshift μ' hμ'
  refine ⟨μ' - w, hw, ?_⟩
  have hnn : ∀ F : V → 𝕜, 0 ≤ ∑ v, Γ v * ‖F v‖ ^ 2 := fun F ↦
    sum_nonneg fun v _ ↦ mul_nonneg (hΓ v) (sq_nonneg _)
  have ha0 := hnn (A - X *ᵥ μ')
  -- `X μ' = A + -(A - X μ')`
  have hg2 : ∑ v, Γ v * ‖(X *ᵥ μ') v‖ ^ 2 ≤
      2 * (∑ v, Γ v * ‖A v‖ ^ 2 + ∑ v, Γ v * ‖(A - X *ᵥ μ') v‖ ^ 2) := by
    have e1 : X *ᵥ μ' = A + -(A - X *ᵥ μ') := by abel
    have h := sum_mul_norm_add_sq_le hΓ A (-(A - X *ᵥ μ'))
    rw [← e1] at h
    simpa only [Pi.neg_apply, norm_neg] using h
  have hm2 : ∑ x, Γ₂ x * ‖μ' x‖ ^ 2 ≤
      cN * (2 * (∑ v, Γ v * ‖A v‖ ^ 2 + ∑ v, Γ v * ‖(A - X *ᵥ μ') v‖ ^ 2)) :=
    (hpoinc μ' hμ').trans (mul_le_mul_of_nonneg_left hg2 hcN)
  -- the energies of the slice element of `N'`
  have hC2 : ∑ p, ‖(C *ᵥ (A - X *ᵥ μ')) p‖ ^ 2 ≤
      2 * (∑ p, ‖(C *ᵥ A) p‖ ^ 2 + e * ∑ x, Γ₂ x * ‖μ' x‖ ^ 2) := by
    have e1 : C *ᵥ (A - X *ᵥ μ') = C *ᵥ A + -(C *ᵥ (X *ᵥ μ')) := by
      rw [mulVec_sub, sub_eq_add_neg]
    have h := sum_mul_norm_add_sq_le (w := fun _ : P ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (C *ᵥ A) (-(C *ᵥ (X *ᵥ μ')))
    rw [← e1] at h
    simp only [Pi.neg_apply, norm_neg, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hCX μ' hμ')) (by norm_num))
  have hQ2 : ∑ b, W b * ‖(Q *ᵥ (A - X *ᵥ μ')) b‖ ^ 2 ≤
      2 * (∑ b, W b * ‖(Q *ᵥ A) b‖ ^ 2 + e' * ∑ x, Γ₂ x * ‖μ' x‖ ^ 2) := by
    have e1 : Q *ᵥ (A - X *ᵥ μ') = Q *ᵥ A + -(Q *ᵥ (X *ᵥ μ')) := by
      rw [mulVec_sub, sub_eq_add_neg]
    have h := sum_mul_norm_add_sq_le hW (Q *ᵥ A) (-(Q *ᵥ (X *ᵥ μ')))
    rw [← e1] at h
    simp only [Pi.neg_apply, norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hQX μ' hμ')) (by norm_num))
  have hXw2 := hXw.trans (mul_le_mul_of_nonneg_left hm2 hη)
  -- the slice element of `N`
  have e2 : A - X *ᵥ (μ' - w) = (A - X *ᵥ μ') + X *ᵥ w := by
    rw [mulVec_sub]
    abel
  rw [e2]
  refine (sum_mul_norm_add_sq_le hΓ (A - X *ᵥ μ') (X *ᵥ w)).trans ?_
  set a := ∑ v, Γ v * ‖(A - X *ᵥ μ') v‖ ^ 2 with ha
  set bA := ∑ v, Γ v * ‖A v‖ ^ 2 with hbA
  set cA := ∑ p, ‖(C *ᵥ A) p‖ ^ 2 with hcA
  set qA := ∑ b, W b * ‖(Q *ᵥ A) b‖ ^ 2 with hqA
  set m := ∑ x, Γ₂ x * ‖μ' x‖ ^ 2 with hm
  set s := ∑ v, Γ v * ‖(X *ᵥ w) v‖ ^ 2 with hs
  have hep : 0 ≤ e + e' := add_nonneg he he'
  have h1 : a ≤ 2 * cP * (cA + qA) + 2 * cP * ((e + e') * m) := by
    have := hP.trans (mul_le_mul_of_nonneg_left (add_le_add hC2 hQ2) hcP)
    linarith
  have h2 : 2 * cP * ((e + e') * m) ≤ 4 * cP * (e + e') * cN * (bA + a) := by
    have := mul_le_mul_of_nonneg_left hm2
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hcP) hep)
    linarith
  have h3 : a ≤ 4 * cP * (cA + qA) + 2 * (4 * cP * (e + e') * cN) * bA := by
    have ht : 0 ≤ 1 - 2 * (4 * cP * (e + e') * cN) := by linarith
    nlinarith [mul_nonneg ht ha0]
  have hk : 0 ≤ 2 + 4 * η * cN := by positivity
  calc 2 * (a + s) ≤ 2 * (a + η * (cN * (2 * (bA + a)))) := by gcongr
    _ = (2 + 4 * η * cN) * a + 4 * η * cN * bA := by ring
    _ ≤ (2 + 4 * η * cN) * (4 * cP * (cA + qA) + 2 * (4 * cP * (e + e') * cN) * bA) +
          4 * η * cN * bA := by gcongr
    _ = _ := by ring

end Matrix
