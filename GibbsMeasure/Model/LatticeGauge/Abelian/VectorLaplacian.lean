/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.AxialCoercive
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Weitzenbock
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizer

/-!
# The flat vector Laplacian is the componentwise Laplacian

On a finite abelian group `X` with steps `e : ι → X` (the torus `(ℤ/M)^ι` with `e = Pi.single · 1`),
fields on the links are families of fields on the sites, `A_μ(x) = A(x, μ)`, and a matrix `T` on
the sites acts on them componentwise (`linkDiag T`, `(linkDiag T)(l, l') = [l.dir = l'.dir]
T(l.site, l'.site)`; `linkDiag_mul`, `linkDiag_inv`, `linkDiag_mulVec`).

**Theorem** (`transpose_curl_mul_add_gradient_mul_transpose`). The vector Laplacian
`Δ_v = curlᵀ curl + ∇ ∇ᵀ` is the componentwise scalar Laplacian, `Δ_v = linkDiag (∇ᵀ ∇)`.

This is the Weitzenböck identity `Matrix.weitzenbock` for the difference operators
`N_μ = S_μ - 1` (`diffMatrix`, `S_μ` the translation by `e μ`): the curl is
`(N_μ A_ν - N_ν A_μ)(x)` on the plaquette `(x; μ < ν)` (`curl_apply_eq_diffMatrix`),
`∇ᵀ A = ∑_μ N_μᵀ A_μ` (`transpose_gradient_mulVec_eq_sum`), and the curvature term vanishes since
translations commute (`diffMatrix_mul_transpose_comm`). Both sides are symmetric, so the identity
of the quadratic forms is the identity of the matrices (`Matrix.IsSymm.ext_of_dotProduct_mulVec`).
-/

@[expose] public section

open Finset Matrix Function

namespace LatticeGauge.Abelian

/-! ### Componentwise matrices on the links -/

section LinkDiag

variable {X ι : Type*} [DecidableEq ι]

variable (ι) in
/-- **The componentwise action** of a matrix on the sites on the fields on the links:
`(linkDiag T)(l, l') = [l.dir = l'.dir] T(l.site, l'.site)`. -/
def linkDiag (T : Matrix X X ℝ) : Matrix (LatticeLink X ι) (LatticeLink X ι) ℝ :=
  (blockDiagonal fun _ : ι ↦ T).submatrix LatticeLink.equivProd LatticeLink.equivProd

theorem linkDiag_apply (T : Matrix X X ℝ) (l l' : LatticeLink X ι) :
    linkDiag ι T l l' = if l.dir = l'.dir then T l.site l'.site else 0 := by
  rw [linkDiag, submatrix_apply, LatticeLink.equivProd_apply, LatticeLink.equivProd_apply,
    blockDiagonal_apply']

theorem linkDiag_one [DecidableEq X] : linkDiag ι (1 : Matrix X X ℝ) = 1 := by
  rw [linkDiag]
  have : (blockDiagonal fun _ : ι ↦ (1 : Matrix X X ℝ)) = 1 := blockDiagonal_one
  rw [this, submatrix_one_equiv]

theorem linkDiag_transpose (T : Matrix X X ℝ) : (linkDiag ι T)ᵀ = linkDiag ι Tᵀ := by
  ext l l'
  simp only [transpose_apply, linkDiag_apply, eq_comm (a := l'.dir)]

theorem linkDiag_add (T S : Matrix X X ℝ) : linkDiag ι (T + S) = linkDiag ι T + linkDiag ι S := by
  ext l l'
  simp only [Matrix.add_apply, linkDiag_apply]
  split_ifs <;> simp

theorem linkDiag_smul (c : ℝ) (T : Matrix X X ℝ) : linkDiag ι (c • T) = c • linkDiag ι T := by
  ext l l'
  simp only [Matrix.smul_apply, linkDiag_apply]
  split_ifs <;> simp

theorem linkDiag_sub (T S : Matrix X X ℝ) : linkDiag ι (T - S) = linkDiag ι T - linkDiag ι S := by
  ext l l'
  simp only [Matrix.sub_apply, linkDiag_apply]
  split_ifs <;> simp

variable [Fintype X] [Fintype ι]

theorem linkDiag_mul (T S : Matrix X X ℝ) : linkDiag ι T * linkDiag ι S = linkDiag ι (T * S) := by
  rw [linkDiag, linkDiag, linkDiag, submatrix_mul_equiv, blockDiagonal_mul]

/-- **The inverse of a componentwise matrix is componentwise.** -/
theorem linkDiag_inv [DecidableEq X] {T : Matrix X X ℝ} (hT : IsUnit T.det) :
    (linkDiag ι T)⁻¹ = linkDiag ι T⁻¹ :=
  inv_eq_left_inv (by rw [linkDiag_mul, nonsing_inv_mul T hT, linkDiag_one])

theorem isUnit_det_linkDiag [DecidableEq X] {T : Matrix X X ℝ} (hT : IsUnit T.det) :
    IsUnit (linkDiag ι T).det :=
  isUnit_det_of_left_inverse (by rw [linkDiag_mul, nonsing_inv_mul T hT, linkDiag_one] :
    linkDiag ι T⁻¹ * linkDiag ι T = 1)

/-- **A componentwise matrix acts on each component**: `(linkDiag T A)(x, μ) = (T A_μ)(x)`. -/
theorem linkDiag_mulVec (T : Matrix X X ℝ) (A : LatticeLink X ι → ℝ) (l : LatticeLink X ι) :
    (linkDiag ι T *ᵥ A) l = (T *ᵥ fun x ↦ A ⟨x, l.dir⟩) l.site := by
  simp only [mulVec, dotProduct, linkDiag_apply, ite_mul, zero_mul]
  rw [sum_latticeLink_eq, sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_ite_eq]
  simp

/-- The quadratic form of a componentwise matrix is the sum over the components. -/
theorem dotProduct_linkDiag_mulVec (T : Matrix X X ℝ) (A : LatticeLink X ι → ℝ) :
    A ⬝ᵥ (linkDiag ι T *ᵥ A) =
      ∑ μ, (fun x ↦ A ⟨x, μ⟩) ⬝ᵥ (T *ᵥ fun x ↦ A ⟨x, μ⟩) := by
  rw [dotProduct, sum_latticeLink_eq]
  refine sum_congr rfl fun μ _ ↦ ?_
  simp only [linkDiag_mulVec, dotProduct]

end LinkDiag

/-! ### The difference operators and the flat Weitzenböck identity -/

section Weitzenbock

variable {X ι : Type*} [Fintype X] [DecidableEq X] [AddCommGroup X] (e : ι → X)

/-- **The difference matrix** in the direction `μ`: `(N_μ χ)(y) = χ(y + e μ) - χ(y)`, the rows of
the gradient in the direction `μ`. -/
noncomputable def diffMatrix (μ : ι) : Matrix X X ℝ :=
  of fun y x ↦ LinearMap.toMatrix' (gradient (X := X) (ι := ι) e) ⟨y, μ⟩ x

/-- The translation matrix `S_μ`, `(S_μ χ)(y) = χ(y + e μ)`. -/
def shiftMatrix (μ : ι) : Matrix X X ℝ :=
  of fun y x ↦ if y + e μ = x then 1 else 0

theorem diffMatrix_eq (μ : ι) : diffMatrix e μ = shiftMatrix e μ - 1 := by
  ext y x
  simp only [diffMatrix, shiftMatrix, of_apply, LinearMap.toMatrix'_apply, gradient_apply,
    LatticeLink.target, Pi.single_apply, Matrix.sub_apply, Matrix.one_apply]

theorem diffMatrix_mulVec (μ : ι) (χ : X → ℝ) (y : X) :
    (diffMatrix e μ *ᵥ χ) y = gradient e χ ⟨y, μ⟩ := by
  have h := congrFun (LinearMap.toMatrix'_mulVec (gradient (X := X) (ι := ι) e) χ) ⟨y, μ⟩
  rw [← h]
  rfl

/-- Translations commute: `S_ν S_μᵀ = S_μᵀ S_ν`. -/
theorem shiftMatrix_mul_transpose_comm (μ ν : ι) :
    shiftMatrix e ν * (shiftMatrix e μ)ᵀ = (shiftMatrix e μ)ᵀ * shiftMatrix e ν := by
  ext y x
  simp only [Matrix.mul_apply, transpose_apply, shiftMatrix, of_apply, ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq]
  simp only [mem_univ, ↓reduceIte]
  rw [sum_eq_single (y - e μ)
    (fun z _ hz ↦ ite_eq_right_iff.2 fun h ↦ absurd (eq_sub_of_add_eq h) hz) (by simp)]
  simp only [sub_add_cancel, ↓reduceIte]
  refine if_congr ?_ rfl rfl
  rw [eq_comm, sub_add_eq_add_sub, sub_eq_iff_eq_add]

/-- Differences commute: `N_ν N_μᵀ = N_μᵀ N_ν`. -/
theorem diffMatrix_mul_transpose_comm (μ ν : ι) :
    diffMatrix e ν * (diffMatrix e μ)ᵀ = (diffMatrix e μ)ᵀ * diffMatrix e ν := by
  rw [diffMatrix_eq, diffMatrix_eq, transpose_sub, transpose_one]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul,
    shiftMatrix_mul_transpose_comm]
  abel

variable [Fintype ι]

/-- `∇ᵀ A = ∑_μ N_μᵀ A_μ`. -/
theorem transpose_gradient_mulVec_eq_sum (A : LatticeLink X ι → ℝ) :
    (LinearMap.toMatrix' (gradient (X := X) (ι := ι) e))ᵀ *ᵥ A =
      ∑ μ, (diffMatrix e μ)ᵀ *ᵥ fun x ↦ A ⟨x, μ⟩ := by
  funext x
  simp only [mulVec, dotProduct, transpose_apply, Finset.sum_apply]
  rw [sum_latticeLink_eq]
  rfl

variable [LinearOrder ι]

omit [Fintype ι] in
/-- **The curl through the differences**: `curl A (x; μ < ν) = (N_μ A_ν - N_ν A_μ)(x)`. -/
theorem curl_apply_eq_diffMatrix (A : LatticeLink X ι → ℝ) (p : LatticePlaquette X ι) :
    curl e A p = (diffMatrix e p.dir1 *ᵥ fun x ↦ A ⟨x, p.dir2⟩) p.site -
      (diffMatrix e p.dir2 *ᵥ fun x ↦ A ⟨x, p.dir1⟩) p.site := by
  rw [diffMatrix_mulVec, diffMatrix_mulVec, curl_apply, gradient_apply, gradient_apply]
  simp only [LatticeLink.target]
  ring

variable [DecidableEq ι]

/-- **The flat vector Laplacian is the componentwise Laplacian**:
`curlᵀ curl + ∇ ∇ᵀ = linkDiag (∇ᵀ ∇)`. -/
theorem transpose_curl_mul_add_gradient_mul_transpose :
    (LinearMap.toMatrix' (curl (X := X) (ι := ι) e))ᵀ * LinearMap.toMatrix' (curl e) +
        LinearMap.toMatrix' (gradient (X := X) (ι := ι) e) *
          (LinearMap.toMatrix' (gradient (X := X) (ι := ι) e))ᵀ =
      linkDiag ι ((LinearMap.toMatrix' (gradient (X := X) (ι := ι) e))ᵀ *
        LinearMap.toMatrix' (gradient (X := X) (ι := ι) e)) := by
  set C := LinearMap.toMatrix' (curl (X := X) (ι := ι) e)
  set M := LinearMap.toMatrix' (gradient (X := X) (ι := ι) e)
  refine IsSymm.ext_of_dotProduct_mulVec ?_ ?_ fun A ↦ ?_
  · rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose]
  · rw [IsSymm, linkDiag_transpose, transpose_mul, transpose_transpose]
  set N := diffMatrix e
  set a : ι → X → ℝ := fun μ x ↦ A ⟨x, μ⟩
  have hW := Matrix.weitzenbock (𝕜 := ℝ) N a
  simp only [conjTranspose_eq_transpose_of_trivial, star_trivial, RCLike.re_to_real] at hW
  have hcomm : ∀ μ ν, N ν * (N μ)ᵀ - (N μ)ᵀ * N ν = 0 := fun μ ν ↦ by
    rw [diffMatrix_mul_transpose_comm, sub_self]
  simp only [hcomm, zero_mulVec, dotProduct_zero, sum_const_zero, add_zero] at hW
  -- the left side
  have hL : A ⬝ᵥ ((Cᵀ * C + M * Mᵀ) *ᵥ A) = (C *ᵥ A) ⬝ᵥ (C *ᵥ A) + (Mᵀ *ᵥ A) ⬝ᵥ (Mᵀ *ᵥ A) := by
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      dotProduct_mulVec A M, vecMul_transpose, ← mulVec_transpose]
  -- the curl
  have hC : (C *ᵥ A) ⬝ᵥ (C *ᵥ A) =
      (∑ μ, ∑ ν, (N μ *ᵥ a ν - N ν *ᵥ a μ) ⬝ᵥ (N μ *ᵥ a ν - N ν *ᵥ a μ)) / 2 := by
    have hCA : C *ᵥ A = curl e A := LinearMap.toMatrix'_mulVec _ A
    rw [hCA, dotProduct]
    rw [← (LatticePlaquette.equivProd (X := X) (ι := ι)).symm.sum_comp, Fintype.sum_prod_type,
      sum_comm]
    have hf := Fintype.sum_subtype_lt_eq_half (ι := ι)
      (f := fun μ ν ↦ (N μ *ᵥ a ν - N ν *ᵥ a μ) ⬝ᵥ (N μ *ᵥ a ν - N ν *ᵥ a μ))
      (fun μ ν ↦ by rw [← neg_sub, neg_dotProduct, dotProduct_neg, neg_neg])
      (fun μ ↦ by rw [sub_self, zero_dotProduct])
    rw [← hf]
    refine sum_congr rfl fun q _ ↦ ?_
    simp only [dotProduct, Pi.sub_apply]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [curl_apply_eq_diffMatrix]
    rfl
  -- the divergence
  have hD : Mᵀ *ᵥ A = ∑ μ, (N μ)ᵀ *ᵥ a μ := transpose_gradient_mulVec_eq_sum e A
  -- the right side
  have hR : A ⬝ᵥ (linkDiag ι (Mᵀ * M) *ᵥ A) = ∑ μ, ∑ ν, (N ν *ᵥ a μ) ⬝ᵥ (N ν *ᵥ a μ) := by
    rw [dotProduct_linkDiag_mulVec]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct,
      sum_latticeLink_eq]
    refine sum_congr rfl fun ν _ ↦ ?_
    simp only [dotProduct]
    refine sum_congr rfl fun x _ ↦ ?_
    have hMa : (M *ᵥ a μ) ⟨x, ν⟩ = (N ν *ᵥ a μ) x := by
      rw [diffMatrix_mulVec]
      exact congrFun (LinearMap.toMatrix'_mulVec (gradient (X := X) (ι := ι) e) (a μ)) ⟨x, ν⟩
    rw [hMa]
  rw [hL, hC, hD, hR, hW]

end Weitzenbock

end LatticeGauge.Abelian
