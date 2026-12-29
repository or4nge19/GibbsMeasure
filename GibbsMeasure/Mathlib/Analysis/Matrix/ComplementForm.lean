/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockCombesThomas

/-!
# The form of `H - (1 - M)ᴴ H (1 - M)` in a scaled norm

For a Hermitian `H`, `H - (1 - M)ᴴ H (1 - M) = H M + (H M)ᴴ - Mᴴ (H M)`: the change of the form of
`H` under the complement `1 - M` of a correction `M` is carried by `H M`
(`Matrix.sub_conjTranspose_one_sub_mul_eq`). In a norm scaled by a positive `σ` its form is
bounded by the `ℓ²` operator norms of `σ (H M) σ` and of `σ⁻¹ M σ`
(`Matrix.norm_star_dotProduct_sub_conjTranspose_one_sub_mul_mulVec_le`):
`‖⟨v, (H - (1 - M)ᴴ H (1 - M)) v⟩‖ ≤ ‖σ (H M) σ‖ (2 + ‖σ⁻¹ M σ‖) ∑ ‖v‖² / σ²`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- For a Hermitian `H`, `H - (1 - M)ᴴ H (1 - M) = H M + (H M)ᴴ - Mᴴ (H M)`. -/
theorem sub_conjTranspose_one_sub_mul_eq {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    (M : Matrix ι ι 𝕜) :
    H - (1 - M)ᴴ * H * (1 - M) = H * M + (H * M)ᴴ - Mᴴ * (H * M) := by
  have hH' : Hᴴ = H := hH
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hH']
  noncomm_ring

/-- **The form of `H - (1 - M)ᴴ H (1 - M)` in a scaled norm**: for a Hermitian `H`, a matrix `M`
and a positive scaling `σ`,
`‖⟨v, (H - (1 - M)ᴴ H (1 - M)) v⟩‖ ≤ ‖σ (H M) σ‖ (2 + ‖σ⁻¹ M σ‖) ∑ ‖v‖² / σ²`. -/
theorem norm_star_dotProduct_sub_conjTranspose_one_sub_mul_mulVec_le {H : Matrix ι ι 𝕜}
    (hH : H.IsHermitian) (M : Matrix ι ι 𝕜) {σ : ι → ℝ} (hσ : ∀ x, 0 < σ x) (v : ι → 𝕜) :
    ‖star v ⬝ᵥ ((H - (1 - M)ᴴ * H * (1 - M)) *ᵥ v)‖ ≤
      ‖diagonal (fun x ↦ (σ x : 𝕜)) * (H * M) * diagonal (fun x ↦ (σ x : 𝕜))‖ *
        (2 + ‖diagonal (fun x ↦ (σ x : 𝕜)⁻¹) * M * diagonal (fun x ↦ (σ x : 𝕜))‖) *
        ∑ x, ‖v x‖ ^ 2 / σ x ^ 2 := by
  set D := diagonal (fun x ↦ (σ x : 𝕜)) with hD
  set Di := diagonal (fun x ↦ (σ x : 𝕜)⁻¹) with hDi
  set w : ι → 𝕜 := fun x ↦ v x / (σ x : 𝕜) with hw
  have hσ0 (x : ι) : (σ x : 𝕜) ≠ 0 := by exact_mod_cast (hσ x).ne'
  have hv : v = fun x ↦ (σ x : 𝕜) * w x := funext fun x ↦ by
    rw [hw, mul_div_cancel₀ _ (hσ0 x)]
  have hDh : Dᴴ = D := by
    rw [hD, diagonal_conjTranspose]
    congr 1
    funext x
    simp
  have hDih : Diᴴ = Di := by
    rw [hDi, diagonal_conjTranspose]
    congr 1
    funext x
    simp
  have hDiD (X : Matrix ι ι 𝕜) : Di * (D * X) = X := by
    rw [← Matrix.mul_assoc, hDi, hD, diagonal_mul_diagonal]
    have h1 : (fun x ↦ (σ x : 𝕜)⁻¹ * (σ x : 𝕜)) = fun _ ↦ (1 : 𝕜) :=
      funext fun x ↦ inv_mul_cancel₀ (hσ0 x)
    rw [h1, diagonal_one, Matrix.one_mul]
  have hY : D * (H - (1 - M)ᴴ * H * (1 - M)) * D =
      D * (H * M) * D + (D * (H * M) * D)ᴴ - (Di * M * D)ᴴ * (D * (H * M) * D) := by
    rw [sub_conjTranspose_one_sub_mul_eq hH]
    simp only [conjTranspose_mul, hDh, hDih, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul,
      Matrix.sub_mul, Matrix.mul_assoc, hDiD]
  have hform : star v ⬝ᵥ ((H - (1 - M)ᴴ * H * (1 - M)) *ᵥ v) =
      star w ⬝ᵥ ((D * (H - (1 - M)ᴴ * H * (1 - M)) * D) *ᵥ w) := by
    rw [hv, star_dotProduct_mulVec_ofReal_mul]
  have hW : ∑ x, ‖w x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 / σ x ^ 2 := sum_congr rfl fun x _ ↦ by
    rw [hw, norm_div, RCLike.norm_ofReal, abs_of_pos (hσ x), div_pow]
  have hnorm : ‖D * (H - (1 - M)ᴴ * H * (1 - M)) * D‖ ≤
      ‖D * (H * M) * D‖ * (2 + ‖Di * M * D‖) := by
    rw [hY]
    calc ‖D * (H * M) * D + (D * (H * M) * D)ᴴ - (Di * M * D)ᴴ * (D * (H * M) * D)‖
        ≤ ‖D * (H * M) * D + (D * (H * M) * D)ᴴ‖ + ‖(Di * M * D)ᴴ * (D * (H * M) * D)‖ :=
          norm_sub_le _ _
      _ ≤ ‖D * (H * M) * D‖ + ‖(D * (H * M) * D)ᴴ‖ +
          ‖(Di * M * D)ᴴ‖ * ‖D * (H * M) * D‖ :=
          add_le_add (norm_add_le _ _) (l2_opNorm_mul _ _)
      _ = ‖D * (H * M) * D‖ * (2 + ‖Di * M * D‖) := by
          rw [l2_opNorm_conjTranspose, l2_opNorm_conjTranspose]
          ring
  rw [hform]
  calc ‖star w ⬝ᵥ ((D * (H - (1 - M)ᴴ * H * (1 - M)) * D) *ᵥ w)‖
      ≤ ‖D * (H - (1 - M)ᴴ * H * (1 - M)) * D‖ * ∑ x, ‖w x‖ ^ 2 :=
        norm_star_dotProduct_mulVec_le_l2_opNorm _ w
    _ ≤ ‖D * (H * M) * D‖ * (2 + ‖Di * M * D‖) * ∑ x, ‖v x‖ ^ 2 / σ x ^ 2 := by
        rw [hW]
        exact mul_le_mul_of_nonneg_right hnorm (sum_nonneg fun x _ ↦ by positivity)

end Matrix
