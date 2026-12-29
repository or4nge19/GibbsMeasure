/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Conjugation on finite Euclidean space

Coordinate conjugation is an antiunitary over any `RCLike` scalar field. Its norm
identity is the existing real linear isometry on the finite Lp product.
-/

@[expose] public section

noncomputable section

namespace EuclideanSpace

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- Coordinate conjugation, bundled as an antiunitary on the original Euclidean space. -/
def conjLIE : EuclideanSpace 𝕜 ι ≃ₗᵢ⋆[𝕜] EuclideanSpace 𝕜 ι where
  toFun x := WithLp.toLp 2 fun i ↦ star (x i)
  invFun x := WithLp.toLp 2 fun i ↦ star (x i)
  left_inv x := by ext i; exact star_star _
  right_inv x := by ext i; exact star_star _
  map_add' x y := by ext i; exact star_add _ _
  map_smul' c x := by
    ext i
    exact map_mul (starRingEnd 𝕜) c (x i)
  norm_map' x := (LinearIsometryEquiv.piLpCongrRight 2
    (fun _ : ι ↦ (RCLike.conjLIE : 𝕜 ≃ₗᵢ[ℝ] 𝕜))).norm_map x

@[simp]
theorem conjLIE_apply (x : EuclideanSpace 𝕜 ι) (i : ι) : conjLIE x i = star (x i) := rfl

@[simp]
theorem conjLIE_symm : (conjLIE (𝕜 := 𝕜) (ι := ι)).symm = conjLIE := by
  ext x i
  rfl

end EuclideanSpace
