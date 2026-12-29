/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizer

/-!
# Real complex matrices and the nonsingular inverse

A complex matrix is *real* when `M.map (starRingEnd ℂ) = M`. Real matrices are closed under
`H (Q H)⁻¹` and the constrained minimiser `G Qᴴ (Q G Qᴴ)⁻¹` (no invertibility assumed), a real
Hermitian matrix is symmetric, and for a real `Q` the matrix `Qᴴ` is the transpose of `Q` in the
bilinear dot product.
-/

@[expose] public section

namespace Matrix

/-- `H (Q H)⁻¹` is real for real `Q` and `H`; no invertibility is assumed. -/
theorem map_starRingEnd_mul_mul_nonsing_inv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {Q : Matrix m n ℂ} {H : Matrix n m ℂ} (hQ : Q.map (starRingEnd ℂ) = Q)
    (hH : H.map (starRingEnd ℂ) = H) :
    (H * (Q * H)⁻¹).map (starRingEnd ℂ) = H * (Q * H)⁻¹ := by
  have h : ∀ M : Matrix m m ℂ, M.map (starRingEnd ℂ) = Mᴴᵀ := fun M ↦ by
    ext i j
    simp [conjTranspose_apply]
  rw [Matrix.map_mul, h (Q * H)⁻¹, conjTranspose_nonsing_inv, transpose_nonsing_inv, ← h,
    Matrix.map_mul, hQ, hH]

/-- The constrained minimiser `G Qᴴ (Q G Qᴴ)⁻¹` of real matrices over a commutative star ring is
real. -/
theorem map_starRingEnd_constrainedMinimizer {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [CommRing K] [StarRing K] {G : Matrix ι ι K} {Q : Matrix κ ι K}
    (hG : G.map (starRingEnd K) = G) (hQ : Q.map (starRingEnd K) = Q) :
    (constrainedMinimizer G Q).map (starRingEnd K) = constrainedMinimizer G Q := by
  have h : ∀ M : Matrix κ κ K, M.map (starRingEnd K) = Mᴴᵀ := fun M ↦ by
    ext i j
    simp only [Matrix.map_apply, transpose_apply, conjTranspose_apply, starRingEnd_apply]
  rw [constrainedMinimizer, Matrix.map_mul, Matrix.map_mul, h (Q * G * Qᴴ)⁻¹,
    conjTranspose_nonsing_inv, transpose_nonsing_inv, ← h, Matrix.map_mul, Matrix.map_mul,
    conjTranspose_map (starRingEnd K) fun _ ↦ rfl, hG, hQ]

/-- A real Hermitian matrix over a commutative star ring is symmetric. -/
theorem IsHermitian.isSymm_of_map_starRingEnd {m K : Type*} [CommSemiring K] [StarRing K]
    {M : Matrix m m K} (hM : M.IsHermitian) (hr : M.map (starRingEnd K) = M) : M.IsSymm :=
  IsSymm.ext fun i j ↦ by
    have h := congrArg (fun X : Matrix m m K ↦ X i j) hr
    simp only [Matrix.map_apply] at h
    exact (hM.apply j i).symm.trans ((starRingEnd_apply (M i j)).symm.trans h)

/-- For a real `Q`, `x ⬝ᵥ Qᴴ z = (Q x) ⬝ᵥ z` in the dot product without conjugation. -/
theorem dotProduct_conjTranspose_mulVec_of_map_starRingEnd {m n K : Type*} [Fintype m]
    [Fintype n] [CommSemiring K] [StarRing K] {Q : Matrix m n K}
    (hQ : Q.map (starRingEnd K) = Q) (x : n → K) (z : m → K) :
    x ⬝ᵥ (Qᴴ *ᵥ z) = (Q *ᵥ x) ⬝ᵥ z := by
  have hT : Qᴴᵀ = Q := by
    ext i j
    have h := congrArg (fun M : Matrix m n K ↦ M i j) hQ
    simp only [Matrix.map_apply] at h
    rw [transpose_apply, conjTranspose_apply, ← starRingEnd_apply]
    exact h
  rw [dotProduct_mulVec, ← mulVec_transpose, hT]

end Matrix

namespace EuclideanSpace

/-- The operators on `𝕜^κ` whose entries `(T e_j)_i` are fixed by the conjugation are closed under
products. -/
theorem starRingEnd_mul_apply_single_eq {𝕜 κ : Type*} [RCLike 𝕜] [Finite κ] [DecidableEq κ]
    {S T : EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ}
    (hS : ∀ i j, starRingEnd 𝕜 ((S (EuclideanSpace.single j 1)) i) =
      (S (EuclideanSpace.single j 1)) i)
    (hT : ∀ i j, starRingEnd 𝕜 ((T (EuclideanSpace.single j 1)) i) =
      (T (EuclideanSpace.single j 1)) i) (i j : κ) :
    starRingEnd 𝕜 (((S * T) (EuclideanSpace.single j 1)) i) =
      ((S * T) (EuclideanSpace.single j 1)) i := by
  have : Fintype κ := Fintype.ofFinite κ
  have hexp : ∀ w : EuclideanSpace 𝕜 κ,
      (S w) i = ∑ l, (S (EuclideanSpace.single l 1)) i * w l := fun w ↦ by
    conv_lhs => rw [← (EuclideanSpace.basisFun κ 𝕜).sum_repr w]
    simp [map_sum, mul_comm]
  have e : ((S * T) (EuclideanSpace.single j 1)) i = (S (T (EuclideanSpace.single j 1))) i := rfl
  rw [e, hexp, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, hS, hT]

/-- The identity of `𝕜^κ` has real entries. -/
theorem starRingEnd_one_apply_single_eq {𝕜 κ : Type*} [RCLike 𝕜] [DecidableEq κ] (i j : κ) :
    starRingEnd 𝕜 (((1 : EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ)
      (EuclideanSpace.single j 1)) i) =
      ((1 : EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ) (EuclideanSpace.single j 1)) i := by
  have e : ((1 : EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ) (EuclideanSpace.single j 1)) i =
      (EuclideanSpace.single j (1 : 𝕜)) i := rfl
  rw [e, PiLp.single_apply]
  split_ifs <;> simp

end EuclideanSpace

/-- info:
'Matrix.map_starRingEnd_constrainedMinimizer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.map_starRingEnd_constrainedMinimizer

/-- info:
'Matrix.IsHermitian.isSymm_of_map_starRingEnd' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.IsHermitian.isSymm_of_map_starRingEnd

/-- info:
'Matrix.dotProduct_conjTranspose_mulVec_of_map_starRingEnd' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.dotProduct_conjTranspose_mulVec_of_map_starRingEnd

/-- info:
'EuclideanSpace.starRingEnd_mul_apply_single_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanSpace.starRingEnd_mul_apply_single_eq

/-- info:
'EuclideanSpace.starRingEnd_one_apply_single_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanSpace.starRingEnd_one_apply_single_eq
