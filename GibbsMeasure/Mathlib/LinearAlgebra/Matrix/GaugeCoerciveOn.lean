/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaugeCoercive

/-!
# Coercivity of a gauge-fixed form with the curvature bound on the gauge directions of `N` only

`Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect` asks the curvature of every gauge direction to
be small, `‖C X λ‖² ≤ e ‖λ‖²_{Γ₂}` for every `λ`. Its proof applies this bound to two gauge
directions only, both in the set `N` of the slice. This file states the coercivity with the bound
on `N` only (`sum_mul_norm_sq_le_gaugeFixed_of_defect_on`): the case of a background controlled
only where the gauge directions of `N` live.
-/

@[expose] public section

open Finset

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {V Λ P B : Type*} [Fintype V] [Fintype Λ] [Fintype P]
  [Fintype B]

/-- **Coercivity of the gauge-fixed form with an intertwining defect, the curvature bound on `N`
only**: the statement of `sum_mul_norm_sq_le_gaugeFixed_of_defect` with
`‖C X λ‖² ≤ e ‖λ‖²_{Γ₂}` for `λ ∈ N` only. If `3 c_P (e + e') c₄ ≤ 1/2`, then
`‖A‖²_Γ ≤ K (‖C A‖² + ‖R Xᴴ A‖² + ∑ W ‖Q A‖²)`, `K = 18 (1 + c₁) c_P (1 + (e + e') c₃) + 3 c₂`. -/
theorem sum_mul_norm_sq_le_gaugeFixed_of_defect_on (X : Matrix V Λ 𝕜) (C : Matrix P V 𝕜)
    (Q : Matrix B V 𝕜) (R : Matrix Λ Λ 𝕜) (hRR : R * R = R) (W : B → ℝ) (hW : ∀ b, 0 ≤ W b)
    (Γ : V → ℝ) (hΓ : ∀ v, 0 ≤ Γ v) (Γ₂ : Λ → ℝ) (N : Set (Λ → 𝕜)) {c₁ c₂ c₃ c₄ cP e e' : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hcP : 0 ≤ cP) (he : 0 ≤ e) (he' : 0 ≤ e')
    (hRN : ∀ μ ∈ N, R *ᵥ (Xᴴ *ᵥ (X *ᵥ μ)) = Xᴴ *ᵥ (X *ᵥ μ))
    (hsol : ∀ f, ∃ μ ∈ N, Xᴴ *ᵥ (X *ᵥ μ) = R *ᵥ f)
    (hT₀ : ∀ μ ∈ N, ∀ f, Xᴴ *ᵥ (X *ᵥ μ) = R *ᵥ f →
      ∑ v, Γ v * ‖(X *ᵥ μ) v‖ ^ 2 ≤ c₂ * ∑ x, ‖(R *ᵥ f) x‖ ^ 2 ∧
        ∑ x, Γ₂ x * ‖μ x‖ ^ 2 ≤ c₃ * ∑ x, ‖(R *ᵥ f) x‖ ^ 2)
    (hT₁ : ∀ μ ∈ N, ∀ A', Xᴴ *ᵥ (X *ᵥ μ) = R *ᵥ (Xᴴ *ᵥ A') →
      ∑ v, Γ v * ‖(X *ᵥ μ) v‖ ^ 2 ≤ c₁ * ∑ v, Γ v * ‖A' v‖ ^ 2 ∧
        ∑ x, Γ₂ x * ‖μ x‖ ^ 2 ≤ c₄ * ∑ v, Γ v * ‖A' v‖ ^ 2)
    (hQX : ∀ μ ∈ N, ∑ b, W b * ‖(Q *ᵥ (X *ᵥ μ)) b‖ ^ 2 ≤ e' * ∑ x, Γ₂ x * ‖μ x‖ ^ 2)
    (hCX : ∀ μ ∈ N, ∑ p, ‖(C *ᵥ (X *ᵥ μ)) p‖ ^ 2 ≤ e * ∑ x, Γ₂ x * ‖μ x‖ ^ 2)
    (hP : ∀ A', ∃ μ ∈ N, ∑ v, Γ v * ‖(A' - X *ᵥ μ) v‖ ^ 2 ≤
      cP * (∑ p, ‖(C *ᵥ (A' - X *ᵥ μ)) p‖ ^ 2 + ∑ b, W b * ‖(Q *ᵥ (A' - X *ᵥ μ)) b‖ ^ 2))
    (hsmall : 3 * cP * (e + e') * c₄ ≤ 1 / 2) (A : V → 𝕜) :
    ∑ v, Γ v * ‖A v‖ ^ 2 ≤ (18 * (1 + c₁) * cP * (1 + (e + e') * c₃) + 3 * c₂) *
      (∑ p, ‖(C *ᵥ A) p‖ ^ 2 + ∑ x, ‖(R *ᵥ (Xᴴ *ᵥ A)) x‖ ^ 2 +
        ∑ b, W b * ‖(Q *ᵥ A) b‖ ^ 2) := by
  set g := ∑ x, ‖(R *ᵥ (Xᴴ *ᵥ A)) x‖ ^ 2
  set cA := ∑ p, ‖(C *ᵥ A) p‖ ^ 2
  set qA := ∑ b, W b * ‖(Q *ᵥ A) b‖ ^ 2
  have hg : 0 ≤ g := sum_nonneg fun _ _ ↦ by positivity
  have hcA : 0 ≤ cA := sum_nonneg fun _ _ ↦ by positivity
  have hqA : 0 ≤ qA := sum_nonneg fun b _ ↦ mul_nonneg (hW b) (by positivity)
  obtain ⟨μ₀, hμ₀N, hμ₀⟩ := hsol (Xᴴ *ᵥ A)
  obtain ⟨hX₀, hμ₀Γ⟩ := hT₀ μ₀ hμ₀N _ hμ₀
  set A₀ := A - X *ᵥ μ₀
  have hA₀ : R *ᵥ (Xᴴ *ᵥ A₀) = 0 := by
    rw [mulVec_sub, mulVec_sub, hμ₀, mulVec_mulVec (Xᴴ *ᵥ A) R R, hRR, sub_self]
  obtain ⟨μ₁, hμ₁N, hPμ₁⟩ := hP A₀
  set As := A₀ - X *ᵥ μ₁
  have hμ₁ : Xᴴ *ᵥ (X *ᵥ μ₁) = R *ᵥ (Xᴴ *ᵥ (-As)) := by
    have e1 : R *ᵥ (Xᴴ *ᵥ (X *ᵥ μ₁)) = R *ᵥ (Xᴴ *ᵥ A₀) - R *ᵥ (Xᴴ *ᵥ As) := by
      simp only [As, mulVec_sub]
      abel
    rw [← hRN μ₁ hμ₁N, e1, hA₀, zero_sub, mulVec_neg, mulVec_neg]
  obtain ⟨hX₁, hμ₁Γ⟩ := hT₁ μ₁ hμ₁N _ hμ₁
  have hneg : ∑ v, Γ v * ‖(-As) v‖ ^ 2 = ∑ v, Γ v * ‖As v‖ ^ 2 := by simp
  rw [hneg] at hX₁ hμ₁Γ
  set s := ∑ v, Γ v * ‖As v‖ ^ 2
  have hs : 0 ≤ s := sum_nonneg fun v _ ↦ mul_nonneg (hΓ v) (by positivity)
  have hQs : ∑ b, W b * ‖(Q *ᵥ As) b‖ ^ 2 ≤ 3 * (qA + e' * (c₃ * g) + e' * (c₄ * s)) := by
    have e1 : Q *ᵥ As = Q *ᵥ A + -(Q *ᵥ (X *ᵥ μ₀)) + -(Q *ᵥ (X *ᵥ μ₁)) := by
      simp only [As, A₀, mulVec_sub]
      abel
    have h3 := sum_mul_norm_add_add_sq_le hW (Q *ᵥ A) (-(Q *ᵥ (X *ᵥ μ₀)))
      (-(Q *ᵥ (X *ᵥ μ₁)))
    simp only [Pi.neg_apply, norm_neg] at h3
    rw [e1]
    refine h3.trans ?_
    gcongr
    · exact (hQX μ₀ hμ₀N).trans (mul_le_mul_of_nonneg_left hμ₀Γ he')
    · exact (hQX μ₁ hμ₁N).trans (mul_le_mul_of_nonneg_left hμ₁Γ he')
  have hCs : ∑ p, ‖(C *ᵥ As) p‖ ^ 2 ≤ 3 * (cA + e * (c₃ * g) + e * (c₄ * s)) := by
    have e1 : C *ᵥ As = C *ᵥ A + -(C *ᵥ (X *ᵥ μ₀)) + -(C *ᵥ (X *ᵥ μ₁)) := by
      simp only [As, A₀, mulVec_sub]
      abel
    have h3 := sum_mul_norm_add_add_sq_le (Γ := fun _ : P ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (C *ᵥ A) (-(C *ᵥ (X *ᵥ μ₀))) (-(C *ᵥ (X *ᵥ μ₁)))
    simp only [Pi.neg_apply, norm_neg, one_mul] at h3
    rw [e1]
    refine h3.trans ?_
    gcongr
    · exact (hCX μ₀ hμ₀N).trans (mul_le_mul_of_nonneg_left hμ₀Γ he)
    · exact (hCX μ₁ hμ₁N).trans (mul_le_mul_of_nonneg_left hμ₁Γ he)
  have hsl : s ≤ cP * (3 * (cA + e * (c₃ * g) + e * (c₄ * s)) +
      3 * (qA + e' * (c₃ * g) + e' * (c₄ * s))) :=
    hPμ₁.trans (mul_le_mul_of_nonneg_left (add_le_add hCs hQs) hcP)
  have hs2 : s ≤ 2 * cP * (3 * cA + 3 * qA + 3 * (e + e') * c₃ * g) := by nlinarith
  have hA : A = As + X *ᵥ μ₁ + X *ᵥ μ₀ := by simp only [As, A₀]; abel
  have htot := sum_mul_norm_add_add_sq_le hΓ As (X *ᵥ μ₁) (X *ᵥ μ₀)
  rw [← hA] at htot
  calc ∑ v, Γ v * ‖A v‖ ^ 2 ≤ 3 * (s + c₁ * s + c₂ * g) := by
        refine htot.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        linarith
    _ = 3 * (1 + c₁) * s + 3 * c₂ * g := by ring
    _ ≤ 3 * (1 + c₁) * (2 * cP * (3 * cA + 3 * qA + 3 * (e + e') * c₃ * g)) + 3 * c₂ * g := by
        gcongr
    _ ≤ (18 * (1 + c₁) * cP * (1 + (e + e') * c₃) + 3 * c₂) * (cA + g + qA) := by
        have h1 : 0 ≤ (1 + c₁) * cP := by positivity
        have h2 : 0 ≤ (1 + c₁) * cP * ((e + e') * c₃) := by positivity
        nlinarith [mul_nonneg h1 hcA, mul_nonneg h1 hqA, mul_nonneg h2 hcA, mul_nonneg h2 hqA,
          mul_nonneg h1 hg, mul_nonneg h2 hg, mul_nonneg hc₂ hcA, mul_nonneg hc₂ hqA]

end Matrix
