/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Decay

/-!
# The bordered problem of the background field at the flat field

On the torus `(ℤ/LN)^ι` blocked to `(ℤ/N)^ι`, the linearised background-field equations at the
flat field in axial gauge are the bordered problem `T Y = B`, `Dᵀ D Y - Tᵀ μ = ρ` for a field
`Y` off the axial trees and a multiplier `μ` on the coarse links, `D` the curl and `T` the block
average in axial gauge (`axialCurlMatrix`, `Abelian.axialBlockAverage`). With
`M = Dᵀ D + Tᵀ T` (`Abelian.axialForm`, positive definite: `posDef_axialForm`) and
`S = T M⁻¹ Tᵀ`, this file inverts the problem exactly and bounds the inverse uniformly in `N`
(T. Bałaban, CMP 102 (1985), (189)–(190); CMP 95 (1984)).

**The inverse.** `H = M⁻¹ Tᵀ S⁻¹` (`abelianMinimizer`), `Λ = S⁻¹ - 1` (`abelianMultiplier`),
`G = M⁻¹ - M⁻¹ Tᵀ S⁻¹ T M⁻¹ = (1 - H T) M⁻¹` (`axialGreen`, `axialGreen_eq`) and
`G' = -S⁻¹ T M⁻¹ = -Hᵀ` (`axialGreenMultiplier`, `axialGreenMultiplier_eq_neg_transpose`).
Right inverse: `T H = 1` (`axialBlockAverage_mul_minimizer`), `T G = 0`, `Dᵀ D H - Tᵀ Λ = 0`,
`Dᵀ D G - Tᵀ G' = 1` (`axialBlockAverage_mul_axialGreen`,
`transpose_axialCurlMatrix_mul_self_mul_minimizer_sub`,
`transpose_axialCurlMatrix_mul_self_mul_axialGreen_sub`). Left inverse: `H T + G Dᵀ D = 1`,
`G Tᵀ = 0`, `G' Tᵀ = -1`, `G' Dᵀ D + Λ T = 0` (`minimizer_mul_add_axialGreen_mul`,
`axialGreen_mul_transpose_axialBlockAverage`, `axialGreenMultiplier_mul_transpose`,
`axialGreenMultiplier_mul_add_multiplier_mul`).

**Values in a module.** A matrix over a semiring acts on vectors with values in a module,
`matrixAct X v = fun i ↦ ∑ⱼ X(i, j) • v(j)` (the rectangular form of the action of
`Matrix.Module.matrixModule`): `matrixAct_mul`, `one_matrixAct`, additivity in both arguments,
`matrixAct_smul`, the continuous linear map `matrixActCLM 𝕜 X` for scalars `𝕜` commuting with the
entries, and `‖X v‖ ≤ C ‖v‖` in sup norms for rows `∑ⱼ |X(i, j)| ≤ C` (`norm_matrixAct_le`,
`norm_matrixActCLM_le`). For values in any real vector space, `axialBordered_iff`:
`T Y = B ∧ Dᵀ D Y - Tᵀ μ = ρ ↔ Y = H B + G ρ ∧ μ = Λ B + G' ρ`
(`matrixAct_axialBlockAverage_bordered`, `matrixAct_transpose_axialCurlMatrix_mul_self_bordered`
for existence). For real vectors the bordered matrix is injective
(`eq_zero_of_axialBordered_eq_zero`). Off the trees, `abelianBackground` is `H B`
(`abelianBackground_apply_val`).

**Bounds uniform in the volume**, with constants depending on `d = #ι` and `L` only; positions
are the sites of the fine links and the centres of the blocks of the coarse links, at the torus
distance `torusDist`.
* Exponential decay of the kernels of `Λ`, `G'` and `G` (`exists_abs_abelianMultiplier_apply_le`,
  `exists_abs_axialGreenMultiplier_apply_le`, `exists_abs_axialGreen_apply_le`; for `H`:
  `Abelian.exists_abs_axialMinimizer_apply_le`), composing the kernels of Wave 2A
  (`Abelian/AxialDecay.lean`) with `norm_mul_apply_le_of_exp`.
* Row sums of `H`, `G`, `G'`, `Λ`, `T`, `Tᵀ`, `M` and `Dᵀ D` (`exists_sum_abs_minimizer_apply_le`,
  `exists_sum_abs_axialGreen_apply_le`, `exists_sum_abs_axialGreenMultiplier_apply_le`,
  `exists_sum_abs_abelianMultiplier_apply_le`, `exists_sum_abs_axialBlockAverage_apply_le`,
  `exists_sum_abs_transpose_axialBlockAverage_apply_le`, `exists_sum_abs_axialForm_apply_le`,
  `exists_sum_abs_transpose_axialCurlMatrix_mul_self_apply_le`).
* The inverse in sup norms: `‖H B + G ρ‖, ‖Λ B + G' ρ‖ ≤ C (‖B‖ + ‖ρ‖)` for values in any real
  normed space (`exists_norm_axialBordered_le`).

Only the flat field is treated: the bordered problem at a nonflat background is not.
-/

@[expose] public section

open Matrix

namespace LatticeGauge

/-! ### Real matrices acting on vectors with values in a real module -/

section Act

variable {l m n R A : Type*} [Fintype n]

/-- A matrix acting coordinatewise on vectors with values in a module:
`(X v)(i) = ∑ⱼ X(i, j) • v(j)`; for `A = R` this is `X *ᵥ v` (`matrixAct_eq_mulVec`). -/
def matrixAct [Semiring R] [AddCommMonoid A] [Module R A] (X : Matrix m n R) (v : n → A) :
    m → A :=
  fun i ↦ ∑ j, X i j • v j

section Semiring

variable [Semiring R] [AddCommMonoid A] [Module R A]

theorem matrixAct_apply (X : Matrix m n R) (v : n → A) (i : m) :
    matrixAct X v i = ∑ j, X i j • v j :=
  rfl

theorem matrixAct_eq_mulVec (X : Matrix m n R) (v : n → R) : matrixAct X v = X *ᵥ v := by
  funext i
  simp [matrixAct, mulVec, dotProduct]

theorem matrixAct_mul [Fintype l] (X : Matrix m l R) (Y : Matrix l n R) (v : n → A) :
    matrixAct (X * Y) v = matrixAct X (matrixAct Y v) := by
  funext i
  simp only [matrixAct, mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem one_matrixAct [DecidableEq n] (v : n → A) : matrixAct (1 : Matrix n n R) v = v := by
  funext i
  simp [matrixAct, one_apply]

theorem zero_matrixAct (v : n → A) : matrixAct (0 : Matrix m n R) v = 0 := by
  funext i
  simp [matrixAct]

theorem add_matrixAct (X Y : Matrix m n R) (v : n → A) :
    matrixAct (X + Y) v = matrixAct X v + matrixAct Y v := by
  funext i
  simp [matrixAct, add_smul, Finset.sum_add_distrib]

theorem matrixAct_zero (X : Matrix m n R) : matrixAct X (0 : n → A) = 0 := by
  funext i
  simp [matrixAct]

theorem matrixAct_add (X : Matrix m n R) (v w : n → A) :
    matrixAct X (v + w) = matrixAct X v + matrixAct X w := by
  funext i
  simp [matrixAct, smul_add, Finset.sum_add_distrib]

theorem matrixAct_smul {S : Type*} [Monoid S] [DistribMulAction S A] [SMulCommClass R S A]
    (X : Matrix m n R) (s : S) (v : n → A) : matrixAct X (s • v) = s • matrixAct X v := by
  funext i
  simp [matrixAct, smul_comm (X i _) s, Finset.smul_sum]

end Semiring

section Ring

variable [Ring R] [AddCommGroup A] [Module R A]

theorem neg_matrixAct (X : Matrix m n R) (v : n → A) : matrixAct (-X) v = -matrixAct X v := by
  funext i
  simp [matrixAct, neg_smul]

theorem sub_matrixAct (X Y : Matrix m n R) (v : n → A) :
    matrixAct (X - Y) v = matrixAct X v - matrixAct Y v := by
  rw [sub_eq_add_neg, add_matrixAct, neg_matrixAct, sub_eq_add_neg]

theorem matrixAct_neg (X : Matrix m n R) (v : n → A) : matrixAct X (-v) = -matrixAct X v := by
  funext i
  simp [matrixAct, smul_neg]

theorem matrixAct_sub (X : Matrix m n R) (v w : n → A) :
    matrixAct X (v - w) = matrixAct X v - matrixAct X w := by
  rw [sub_eq_add_neg, matrixAct_add, matrixAct_neg, sub_eq_add_neg]

end Ring

section Continuous

variable (𝕜 : Type*) [Semiring 𝕜] [Semiring R] [AddCommMonoid A]
  [Module R A] [Module 𝕜 A] [SMulCommClass R 𝕜 A] [TopologicalSpace A] [ContinuousAdd A]
  [ContinuousConstSMul R A]

/-- `v ↦ X v` as a continuous `𝕜`-linear map, for scalars `𝕜` commuting with `R`. -/
def matrixActCLM (X : Matrix m n R) : (n → A) →L[𝕜] (m → A) where
  toFun := matrixAct X
  map_add' := matrixAct_add X
  map_smul' c v := matrixAct_smul X c v
  cont := continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_apply j).const_smul (X i j)

theorem matrixActCLM_apply (X : Matrix m n R) (v : n → A) :
    matrixActCLM 𝕜 X v = matrixAct X v :=
  rfl

end Continuous

section Norm

variable [SeminormedAddCommGroup A] [NormedSpace ℝ A]

/-- `‖(X v)(i)‖ ≤ (∑ⱼ |X(i, j)|) ‖v‖`, `‖v‖` the sup norm. -/
theorem norm_matrixAct_apply_le (X : Matrix m n ℝ) (v : n → A) (i : m) :
    ‖matrixAct X v i‖ ≤ (∑ j, |X i j|) * ‖v‖ := by
  rw [matrixAct_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)

/-- **Sup norm of the action**: rows `∑ⱼ |X(i, j)| ≤ C` give `‖X v‖ ≤ C ‖v‖`. -/
theorem norm_matrixAct_le [Fintype m] {X : Matrix m n ℝ} {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ i, ∑ j, |X i j| ≤ C) (v : n → A) : ‖matrixAct X v‖ ≤ C * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    (norm_matrixAct_apply_le X v i).trans (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg v))

/-- The operator norm of the action in sup norms is at most any bound on its rows. -/
theorem norm_matrixActCLM_le (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 A]
    [SMulCommClass ℝ 𝕜 A] [Fintype m] {X : Matrix m n ℝ} {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ i, ∑ j, |X i j| ≤ C) : ‖matrixActCLM 𝕜 (A := A) X‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC₀ (norm_matrixAct_le hC₀ hC)

end Norm

end Act

/-! ### The bordered matrix and its inverse -/

section Bordered

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

variable (L N o) in
/-- **The Green's function of the background field** at the flat field, in axial gauge:
`M⁻¹ - M⁻¹ Tᵀ (T M⁻¹ Tᵀ)⁻¹ T M⁻¹`, `M = Dᵀ D + Tᵀ T` (`Abelian.axialForm`), `T` the block
average (`Abelian.axialBlockAverage`). -/
noncomputable def axialGreen : Matrix (Abelian.AxialLink L N o) (Abelian.AxialLink L N o) ℝ :=
  (Abelian.axialForm L N o)⁻¹ - (Abelian.axialForm L N o)⁻¹ *
    (Abelian.axialBlockAverage L N o)ᵀ * (Abelian.axialBlockAverage L N o *
      (Abelian.axialForm L N o)⁻¹ * (Abelian.axialBlockAverage L N o)ᵀ)⁻¹ *
        Abelian.axialBlockAverage L N o * (Abelian.axialForm L N o)⁻¹

variable (L N o) in
/-- **The multiplier of the Green's function**: `-(T M⁻¹ Tᵀ)⁻¹ T M⁻¹`. -/
noncomputable def axialGreenMultiplier :
    Matrix (LatticeLink (ι → ZMod N) ι) (Abelian.AxialLink L N o) ℝ :=
  -((Abelian.axialBlockAverage L N o * (Abelian.axialForm L N o)⁻¹ *
    (Abelian.axialBlockAverage L N o)ᵀ)⁻¹ * Abelian.axialBlockAverage L N o *
      (Abelian.axialForm L N o)⁻¹)

/-- `M = Dᵀ D + Tᵀ T` is invertible. -/
theorem isUnit_det_axialForm (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    IsUnit (Abelian.axialForm L N o).det :=
  (posDef_axialForm ho ho').det_pos.ne'.isUnit

/-- The block-averaged propagator `S = T M⁻¹ Tᵀ` is invertible. -/
theorem isUnit_det_axialPropagator (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    IsUnit (Abelian.axialBlockAverage L N o * (Abelian.axialForm L N o)⁻¹ *
      (Abelian.axialBlockAverage L N o)ᵀ).det :=
  (posDef_axialForm ho ho').isUnit_det_mul_inv_mul_transpose
    Abelian.injective_vecMul_axialBlockAverage

/-- `Dᵀ D = M - Tᵀ T`. -/
theorem transpose_axialCurlMatrix_mul_self :
    (axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o =
      Abelian.axialForm L N o -
        (Abelian.axialBlockAverage L N o)ᵀ * Abelian.axialBlockAverage L N o :=
  (add_sub_cancel_right _ _).symm

/-- `G = (1 - H T) M⁻¹`. -/
theorem axialGreen_eq :
    axialGreen L N o = (1 - abelianMinimizer L N o * Abelian.axialBlockAverage L N o) *
      (Abelian.axialForm L N o)⁻¹ :=
  (one_sub_constrainedMinimizer_mul_mul (G := (Abelian.axialForm L N o)⁻¹)
    (Q := Abelian.axialBlockAverage L N o)).symm

/-- `M H = Tᵀ (T M⁻¹ Tᵀ)⁻¹`. -/
theorem axialForm_mul_minimizer (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    Abelian.axialForm L N o * abelianMinimizer L N o =
      (Abelian.axialBlockAverage L N o)ᵀ * (Abelian.axialBlockAverage L N o *
        (Abelian.axialForm L N o)⁻¹ * (Abelian.axialBlockAverage L N o)ᵀ)⁻¹ := by
  rw [abelianMinimizer, Abelian.axialMinimizer, constrainedMinimizer, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ (isUnit_det_axialForm ho ho')]

/-- `T G = 0`. -/
theorem axialBlockAverage_mul_axialGreen (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    Abelian.axialBlockAverage L N o * axialGreen L N o = 0 := by
  rw [axialGreen_eq, ← Matrix.mul_assoc, abelianMinimizer, Abelian.axialMinimizer,
    mul_one_sub_constrainedMinimizer_mul (isUnit_det_axialPropagator ho ho'), Matrix.zero_mul]

/-- `G Tᵀ = 0`. -/
theorem axialGreen_mul_transpose_axialBlockAverage (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    axialGreen L N o * (Abelian.axialBlockAverage L N o)ᵀ = 0 := by
  rw [axialGreen_eq]
  exact one_sub_constrainedMinimizer_mul_mul_mul_transpose (isUnit_det_axialPropagator ho ho')

/-- **The field equation of the minimiser**: `Dᵀ D H - Tᵀ Λ = 0`. -/
theorem transpose_axialCurlMatrix_mul_self_mul_minimizer_sub (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    (axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o * abelianMinimizer L N o -
      (Abelian.axialBlockAverage L N o)ᵀ * abelianMultiplier L N o = 0 := by
  rw [transpose_axialCurlMatrix_mul_self, Matrix.sub_mul, axialForm_mul_minimizer ho ho',
    Matrix.mul_assoc (Abelian.axialBlockAverage L N o)ᵀ, axialBlockAverage_mul_minimizer ho ho',
    Matrix.mul_one, abelianMultiplier, Matrix.mul_sub, Matrix.mul_one, sub_self]

/-- **The field equation of the Green's function**: `Dᵀ D G - Tᵀ G' = 1`, `G'` its multiplier. -/
theorem transpose_axialCurlMatrix_mul_self_mul_axialGreen_sub (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    (axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o * axialGreen L N o -
      (Abelian.axialBlockAverage L N o)ᵀ * axialGreenMultiplier L N o = 1 := by
  have hTG := axialBlockAverage_mul_axialGreen (L := L) (N := N) ho ho'
  rw [transpose_axialCurlMatrix_mul_self, Matrix.sub_mul,
    Matrix.mul_assoc _ (Abelian.axialBlockAverage L N o), hTG, Matrix.mul_zero, sub_zero,
    axialGreen_eq, ← Matrix.mul_assoc (Abelian.axialForm L N o), Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc (Abelian.axialForm L N o), axialForm_mul_minimizer ho ho',
    Matrix.sub_mul, mul_nonsing_inv _ (isUnit_det_axialForm ho ho'), axialGreenMultiplier,
    Matrix.mul_neg, sub_neg_eq_add]
  simp only [Matrix.mul_assoc, sub_add_cancel]

/-- `H T + G Dᵀ D = 1`. -/
theorem minimizer_mul_add_axialGreen_mul (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    abelianMinimizer L N o * Abelian.axialBlockAverage L N o +
      axialGreen L N o * ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) = 1 := by
  have h := axialGreen_mul_transpose_axialBlockAverage (L := L) (N := N) ho ho'
  rw [transpose_axialCurlMatrix_mul_self, Matrix.mul_sub, ← Matrix.mul_assoc, h,
    Matrix.zero_mul, sub_zero, axialGreen_eq, Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnit_det_axialForm ho ho'), Matrix.mul_one, add_sub_cancel]

/-- `G' Tᵀ = -1`. -/
theorem axialGreenMultiplier_mul_transpose (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    axialGreenMultiplier L N o * (Abelian.axialBlockAverage L N o)ᵀ = -1 := by
  rw [axialGreenMultiplier, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Abelian.axialBlockAverage L N o),
    nonsing_inv_mul _ (isUnit_det_axialPropagator ho ho')]

/-- `G' Dᵀ D + Λ T = 0`. -/
theorem axialGreenMultiplier_mul_add_multiplier_mul (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    axialGreenMultiplier L N o * ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) +
      abelianMultiplier L N o * Abelian.axialBlockAverage L N o = 0 := by
  have h := axialGreenMultiplier_mul_transpose (L := L) (N := N) ho ho'
  rw [transpose_axialCurlMatrix_mul_self, Matrix.mul_sub,
    ← Matrix.mul_assoc _ _ (Abelian.axialBlockAverage L N o), h, abelianMultiplier,
    axialGreenMultiplier, Matrix.neg_mul, Matrix.mul_assoc _ _ (Abelian.axialForm L N o),
    nonsing_inv_mul _ (isUnit_det_axialForm ho ho'), Matrix.mul_one, Matrix.neg_mul,
    Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul]
  abel

/-- The multiplier of the Green's function is `-Hᵀ`. -/
theorem axialGreenMultiplier_eq_neg_transpose (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    axialGreenMultiplier L N o = -(abelianMinimizer L N o)ᵀ := by
  have hH : abelianMinimizer L N o =
      constrainedMinimizer (Abelian.axialForm L N o)⁻¹ (Abelian.axialBlockAverage L N o) := rfl
  rw [hH, transpose_constrainedMinimizer (posDef_axialForm ho ho').isSymm_inv,
    axialGreenMultiplier]

/-! ### The bordered problem with values in a real module -/

section Solution

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

/-- **The bordered problem is solved by `(H B + G ρ, Λ B + G' ρ)`**: the block average. -/
theorem matrixAct_axialBlockAverage_bordered (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (B : LatticeLink (ι → ZMod N) ι → A) (ρ : Abelian.AxialLink L N o → A) :
    matrixAct (Abelian.axialBlockAverage L N o)
      (matrixAct (abelianMinimizer L N o) B + matrixAct (axialGreen L N o) ρ) = B := by
  rw [matrixAct_add, ← matrixAct_mul, ← matrixAct_mul, axialBlockAverage_mul_minimizer ho ho',
    axialBlockAverage_mul_axialGreen ho ho', one_matrixAct, zero_matrixAct, add_zero]

/-- **The bordered problem is solved by `(H B + G ρ, Λ B + G' ρ)`**: the field equation
`Dᵀ D Y - Tᵀ μ = ρ`. -/
theorem matrixAct_transpose_axialCurlMatrix_mul_self_bordered (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (B : LatticeLink (ι → ZMod N) ι → A) (ρ : Abelian.AxialLink L N o → A) :
    matrixAct ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o)
        (matrixAct (abelianMinimizer L N o) B + matrixAct (axialGreen L N o) ρ) -
      matrixAct (Abelian.axialBlockAverage L N o)ᵀ
        (matrixAct (abelianMultiplier L N o) B + matrixAct (axialGreenMultiplier L N o) ρ) =
      ρ := by
  have e₁ := congrArg (matrixAct · B)
    (transpose_axialCurlMatrix_mul_self_mul_minimizer_sub (L := L) (N := N) ho ho')
  have e₂ := congrArg (matrixAct · ρ)
    (transpose_axialCurlMatrix_mul_self_mul_axialGreen_sub (L := L) (N := N) ho ho')
  rw [sub_matrixAct, matrixAct_mul ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o),
    matrixAct_mul (Abelian.axialBlockAverage L N o)ᵀ, zero_matrixAct] at e₁
  rw [sub_matrixAct, matrixAct_mul ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o),
    matrixAct_mul (Abelian.axialBlockAverage L N o)ᵀ, one_matrixAct] at e₂
  refine Eq.trans ?_ ((congrArg₂ HAdd.hAdd e₁ e₂).trans (zero_add ρ))
  rw [matrixAct_add, matrixAct_add]
  abel

/-- **Uniqueness for the bordered problem**: `T Y = B` and `Dᵀ D Y - Tᵀ μ = ρ` if and only if
`Y = H B + G ρ` and `μ = Λ B + G' ρ`. -/
theorem axialBordered_iff (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {B : LatticeLink (ι → ZMod N) ι → A} {ρ : Abelian.AxialLink L N o → A}
    {Y : Abelian.AxialLink L N o → A} {μ : LatticeLink (ι → ZMod N) ι → A} :
    matrixAct (Abelian.axialBlockAverage L N o) Y = B ∧
        matrixAct ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) Y -
          matrixAct (Abelian.axialBlockAverage L N o)ᵀ μ = ρ ↔
      Y = matrixAct (abelianMinimizer L N o) B + matrixAct (axialGreen L N o) ρ ∧
        μ = matrixAct (abelianMultiplier L N o) B + matrixAct (axialGreenMultiplier L N o) ρ := by
  constructor
  · rintro ⟨hT, hE⟩
    have hE' : matrixAct ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) Y =
        ρ + matrixAct (Abelian.axialBlockAverage L N o)ᵀ μ := by
      rw [← hE, sub_add_cancel]
    have eY := congrArg (matrixAct · Y) (minimizer_mul_add_axialGreen_mul (L := L) (N := N) ho ho')
    simp only [add_matrixAct, matrixAct_mul (abelianMinimizer L N o),
      matrixAct_mul (axialGreen L N o), one_matrixAct, hT, hE', matrixAct_add] at eY
    rw [← matrixAct_mul, axialGreen_mul_transpose_axialBlockAverage ho ho', zero_matrixAct,
      add_zero] at eY
    have eμ := congrArg (matrixAct · μ)
      (axialGreenMultiplier_mul_transpose (L := L) (N := N) ho ho')
    simp only [matrixAct_mul (axialGreenMultiplier L N o), neg_matrixAct, one_matrixAct] at eμ
    have e₀ := congrArg (matrixAct · Y)
      (axialGreenMultiplier_mul_add_multiplier_mul (L := L) (N := N) ho ho')
    simp only [add_matrixAct, matrixAct_mul (axialGreenMultiplier L N o),
      matrixAct_mul (abelianMultiplier L N o), hT, hE', zero_matrixAct, matrixAct_add] at e₀
    rw [eμ] at e₀
    refine ⟨eY.symm, ?_⟩
    rw [← sub_eq_zero, ← neg_eq_zero, ← e₀]
    abel
  · rintro ⟨rfl, rfl⟩
    exact ⟨matrixAct_axialBlockAverage_bordered ho ho' B ρ,
      matrixAct_transpose_axialCurlMatrix_mul_self_bordered ho ho' B ρ⟩

end Solution

/-- Off the axial trees, the abelian background field is `H B` (`abelianBackground`). -/
theorem abelianBackground_apply_val {A : Type*} [CStarAlgebra A]
    (B : LatticeLink (ι → ZMod N) ι → A) (a : Abelian.AxialLink L N o) :
    abelianBackground L N o B a = matrixAct (abelianMinimizer L N o) B a := by
  simp only [abelianBackground, a.2, ↓reduceDIte]
  rfl

/-- **The bordered matrix at the flat field is injective**: real vectors `y`, `m` with `T y = 0`
and `Dᵀ D y - Tᵀ m = 0` vanish. -/
theorem eq_zero_of_axialBordered_eq_zero (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {y : Abelian.AxialLink L N o → ℝ} {m : LatticeLink (ι → ZMod N) ι → ℝ}
    (hy : Abelian.axialBlockAverage L N o *ᵥ y = 0)
    (hm : ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) *ᵥ y -
      (Abelian.axialBlockAverage L N o)ᵀ *ᵥ m = 0) : y = 0 ∧ m = 0 := by
  simp only [← matrixAct_eq_mulVec] at hy hm
  simpa [matrixAct_zero] using (axialBordered_iff ho ho').1 ⟨hy, hm⟩

end Bordered

/-! ### Row sums -/

section RowSum

variable {I J K : Type*} [Fintype J]

/-- Entries `|X(i, j)| ≤ C f(i, j)` with `∑ⱼ f(i, j) ≤ κ` give rows `∑ⱼ |X(i, j)| ≤ C κ`. -/
theorem sum_abs_apply_le_of_abs_apply_le {X : Matrix I J ℝ} {C κ : ℝ} (f : I → J → ℝ)
    (hC : 0 ≤ C) (hX : ∀ i j, |X i j| ≤ C * f i j) (hκ : ∀ i, ∑ j, f i j ≤ κ) (i : I) :
    ∑ j, |X i j| ≤ C * κ :=
  calc ∑ j, |X i j| ≤ ∑ j, C * f i j := Finset.sum_le_sum fun j _ ↦ hX i j
    _ = C * ∑ j, f i j := (Finset.mul_sum _ _ _).symm
    _ ≤ C * κ := mul_le_mul_of_nonneg_left (hκ i) hC

/-- Rows of a product: `∑ₖ |(X Y)(i, k)| ≤ a b` for rows of `X` at most `a` and of `Y` at most
`b`. -/
theorem sum_abs_mul_apply_le [Fintype K] {X : Matrix I J ℝ} {Y : Matrix J K ℝ} {a b : ℝ}
    (hb : 0 ≤ b) (hX : ∀ i, ∑ j, |X i j| ≤ a) (hY : ∀ j, ∑ k, |Y j k| ≤ b) (i : I) :
    ∑ k, |(X * Y) i k| ≤ a * b :=
  calc ∑ k, |(X * Y) i k| ≤ ∑ k, ∑ j, |X i j| * |Y j k| :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [mul_apply]
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
    _ = ∑ j, |X i j| * ∑ k, |Y j k| := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ j, |X i j| * b :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hY j) (abs_nonneg _)
    _ = (∑ j, |X i j|) * b := (Finset.sum_mul _ _ _).symm
    _ ≤ a * b := mul_le_mul_of_nonneg_right (hX i) hb

end RowSum

/-! ### Bounds uniform in the volume -/

section Bounds

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {o : List ι}

omit [LinearOrder ι] in
variable (ι) in
/-- The constant of the exponential sums over the torus, `d (2 / (1 - e^{-δ}))^d`, is
nonnegative. -/
theorem card_mul_two_div_one_sub_exp_pow_nonneg {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ (Fintype.card ι : ℝ) * (2 / (1 - Real.exp (-δ))) ^ Fintype.card ι := by
  have : (0 : ℝ) < 1 - Real.exp (-δ) := by
    have := Real.exp_lt_one_iff.2 (show -δ < 0 by linarith)
    linarith
  positivity

/-- **The multiplier `Λ = (T M⁻¹ Tᵀ)⁻¹ - 1` decays exponentially**, uniformly in the torus size,
from the decay of the inverse block-averaged propagator
(`Abelian.exists_abs_inv_axialPropagator_apply_le`). -/
theorem exists_abs_abelianMultiplier_apply_le (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) : ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ (N : ℕ) [NeZero N]
      (c c' : LatticeLink (ι → ZMod N) ι), |abelianMultiplier L N o c c'| ≤
        C * Real.exp (-(ε * torusDist (torusBlockCenter L N c.site)
          (torusBlockCenter L N c'.site))) := by
  obtain ⟨C, ε, hC, hε, hS⟩ := Abelian.exists_abs_inv_axialPropagator_apply_le o ho ho' L
  refine ⟨C + 1, ε, by positivity, hε, fun N _ c c' ↦ ?_⟩
  simp only [abelianMultiplier, Matrix.sub_apply, Matrix.one_apply]
  rw [add_mul, one_mul]
  refine (abs_sub _ _).trans (add_le_add (hS N c c') ?_)
  split_ifs with h
  · rw [h, torusDist_self, mul_zero, neg_zero, Real.exp_zero, abs_one]
  · rw [abs_zero]
    exact (Real.exp_pos _).le

/-- **The multiplier of the Green's function decays exponentially**, uniformly in the torus
size: it is `-Hᵀ` (`axialGreenMultiplier_eq_neg_transpose`,
`Abelian.exists_abs_axialMinimizer_apply_le`). -/
theorem exists_abs_axialGreenMultiplier_apply_le (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) : ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ (N : ℕ) [NeZero N]
      (c : LatticeLink (ι → ZMod N) ι) (a : Abelian.AxialLink L N o),
      |axialGreenMultiplier L N o c a| ≤
        C * Real.exp (-(ε * torusDist (torusBlockCenter L N c.site) a.1.site)) := by
  obtain ⟨C, ε, hC, hε, hH⟩ := Abelian.exists_abs_axialMinimizer_apply_le o ho ho' L
  refine ⟨C, ε, hC, hε, fun N _ c a ↦ ?_⟩
  rw [axialGreenMultiplier_eq_neg_transpose ho ho', Matrix.neg_apply, transpose_apply, abs_neg,
    torusDist_comm]
  exact hH N a c

/-- **The Green's function of the background field decays exponentially**, uniformly in the
torus size: `G = M⁻¹ - (H T) M⁻¹`, composing the kernels of
`Abelian.exists_abs_inv_axialForm_apply_le`, `Abelian.exists_abs_axialMinimizer_apply_le` and
`Abelian.abs_axialBlockAverage_apply_le_exp`. -/
theorem exists_abs_axialGreen_apply_le (L : ℕ) [NeZero L] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ (N : ℕ) [NeZero N] (a b : Abelian.AxialLink L N o),
      |axialGreen L N o a b| ≤ C * Real.exp (-(ε * torusDist a.1.site b.1.site)) := by
  obtain ⟨CM, εM, hCM, hεM, hM⟩ := Abelian.exists_abs_inv_axialForm_apply_le o ho ho' L
  obtain ⟨CH, εH, hCH, hεH, hH⟩ := Abelian.exists_abs_axialMinimizer_apply_le o ho ho' L
  set d := Fintype.card ι
  set aT : ℝ := (2 * d * L + 3 * L) * Real.exp (εH * (2 * d * L + 2 * L))
  have haT : 0 ≤ aT := by positivity
  set α : ℝ := min εH εH / 2
  have hα : 0 < α := by simp [α, hεH]
  set β : ℝ := min α εM / 2
  have hβ : 0 < β := by simp [β, hα, hεM]
  set κ₁ : ℝ := d * (2 / (1 - Real.exp (-α))) ^ d
  set κ₂ : ℝ := d * (2 / (1 - Real.exp (-β))) ^ d
  have hκ₁ : 0 ≤ κ₁ := card_mul_two_div_one_sub_exp_pow_nonneg ι hα
  have hκ₂ : 0 ≤ κ₂ := card_mul_two_div_one_sub_exp_pow_nonneg ι hβ
  refine ⟨CM + CH * aT * κ₁ * CM * κ₂, min εM β, by positivity, lt_min hεM hβ,
    fun N _ a b ↦ ?_⟩
  let _ : PseudoMetricSpace (ι → ZMod (L * N)) := torusPseudoMetricSpace (L * N)
  have h₁ := norm_mul_apply_le_of_exp (𝕜 := ℝ)
    (fun a : Abelian.AxialLink L N o ↦ a.1.site)
    (fun c : LatticeLink (ι → ZMod N) ι ↦ torusBlockCenter L N c.site)
    (fun a : Abelian.AxialLink L N o ↦ a.1.site)
    (F := abelianMinimizer L N o) (G := Abelian.axialBlockAverage L N o) (κ := κ₁) hCH haT
    hεH.le hεH.le (fun i j ↦ by rw [Real.norm_eq_abs]; exact hH N i j)
    (fun j k ↦ by
      rw [Real.norm_eq_abs]; exact Abelian.abs_axialBlockAverage_apply_le_exp hεH.le j k)
    (fun i ↦ Abelian.sum_exp_neg_mul_torusDist_center_le (L := L) _ hα)
  have h₂ := norm_mul_apply_le_of_exp (𝕜 := ℝ)
    (fun a : Abelian.AxialLink L N o ↦ a.1.site) (fun a : Abelian.AxialLink L N o ↦ a.1.site)
    (fun a : Abelian.AxialLink L N o ↦ a.1.site)
    (F := abelianMinimizer L N o * Abelian.axialBlockAverage L N o)
    (G := (Abelian.axialForm L N o)⁻¹) (a := CH * aT * κ₁) (κ := κ₂) (by positivity) hCM hα.le
    hεM.le h₁ (fun j k ↦ by rw [Real.norm_eq_abs]; exact hM N j k)
    (fun i ↦ Abelian.sum_exp_neg_mul_torusDist_axialLink_le _ hβ) a b
  rw [Real.norm_eq_abs] at h₂
  have hG : axialGreen L N o a b = (Abelian.axialForm L N o)⁻¹ a b -
      (abelianMinimizer L N o * Abelian.axialBlockAverage L N o *
        (Abelian.axialForm L N o)⁻¹) a b := by
    rw [axialGreen_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
  have hd : 0 ≤ torusDist a.1.site b.1.site := torusDist_nonneg' _ _
  rw [hG, add_mul]
  refine (abs_sub _ _).trans (add_le_add ((hM N a b).trans ?_) (h₂.trans ?_))
  · exact mul_le_mul_of_nonneg_left (exp_neg_mul_le_of_le (min_le_left _ _) hd) hCM
  · exact mul_le_mul_of_nonneg_left (exp_neg_mul_le_of_le (min_le_right _ _) hd) (by positivity)

/-- Rows of the minimiser `H`, uniformly in the torus size. -/
theorem exists_sum_abs_minimizer_apply_le (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (a : Abelian.AxialLink L N o),
      ∑ c, |abelianMinimizer L N o a c| ≤ C := by
  obtain ⟨C, ε, hC, hε, hH⟩ := Abelian.exists_abs_axialMinimizer_apply_le o ho ho' L
  exact ⟨C * _, mul_nonneg hC (card_mul_two_div_one_sub_exp_pow_nonneg ι hε), fun N _ a ↦
    sum_abs_apply_le_of_abs_apply_le _ hC (hH N)
      (fun a ↦ Abelian.sum_exp_neg_mul_torusDist_center_le (L := L) a.1.site hε) a⟩

/-- Rows of the Green's function `G`, uniformly in the torus size. -/
theorem exists_sum_abs_axialGreen_apply_le (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (a : Abelian.AxialLink L N o),
      ∑ b, |axialGreen L N o a b| ≤ C := by
  obtain ⟨C, ε, hC, hε, hG⟩ := exists_abs_axialGreen_apply_le L ho ho'
  exact ⟨C * _, mul_nonneg hC (card_mul_two_div_one_sub_exp_pow_nonneg ι hε), fun N _ a ↦
    sum_abs_apply_le_of_abs_apply_le _ hC (hG N)
      (fun a ↦ Abelian.sum_exp_neg_mul_torusDist_axialLink_le a.1.site hε) a⟩

/-- Rows of the multiplier `G'` of the Green's function, uniformly in the torus size. -/
theorem exists_sum_abs_axialGreenMultiplier_apply_le (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N]
      (c : LatticeLink (ι → ZMod N) ι), ∑ a, |axialGreenMultiplier L N o c a| ≤ C := by
  obtain ⟨C, ε, hC, hε, hG⟩ := exists_abs_axialGreenMultiplier_apply_le L ho ho'
  exact ⟨C * _, mul_nonneg hC (card_mul_two_div_one_sub_exp_pow_nonneg ι hε), fun N _ c ↦
    sum_abs_apply_le_of_abs_apply_le _ hC (hG N)
      (fun c ↦ Abelian.sum_exp_neg_mul_torusDist_axialLink_le
        (torusBlockCenter L N c.site) hε) c⟩

/-- Rows of the multiplier `Λ`, uniformly in the torus size. -/
theorem exists_sum_abs_abelianMultiplier_apply_le (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N]
      (c : LatticeLink (ι → ZMod N) ι), ∑ c', |abelianMultiplier L N o c c'| ≤ C := by
  obtain ⟨C, ε, hC, hε, hΛ⟩ := exists_abs_abelianMultiplier_apply_le L ho ho'
  exact ⟨C * _, mul_nonneg hC (card_mul_two_div_one_sub_exp_pow_nonneg ι hε), fun N _ c ↦
    sum_abs_apply_le_of_abs_apply_le _ hC (hΛ N)
      (fun c ↦ Abelian.sum_exp_neg_mul_torusDist_center_le (L := L)
        (torusBlockCenter L N c.site) hε) c⟩

/-- Rows of the block average `T` in axial gauge, uniformly in the torus size. -/
theorem exists_sum_abs_axialBlockAverage_apply_le (L : ℕ) [NeZero L] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod N) ι),
      ∑ a, |Abelian.axialBlockAverage L N o c a| ≤ C := by
  set d := Fintype.card ι
  have hκ := card_mul_two_div_one_sub_exp_pow_nonneg ι one_pos
  refine ⟨(2 * d * L + 3 * L) * Real.exp (1 * (2 * d * L + 2 * L)) *
    (d * (2 / (1 - Real.exp (-1))) ^ d), by positivity, fun N _ c ↦ ?_⟩
  exact sum_abs_apply_le_of_abs_apply_le _ (by positivity)
    (fun c a ↦ Abelian.abs_axialBlockAverage_apply_le_exp zero_le_one c a)
    (fun c ↦ Abelian.sum_exp_neg_mul_torusDist_axialLink_le (torusBlockCenter L N c.site)
      one_pos) c

/-- Rows of the transposed block average `Tᵀ` in axial gauge, uniformly in the torus size. -/
theorem exists_sum_abs_transpose_axialBlockAverage_apply_le (L : ℕ) [NeZero L] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (a : Abelian.AxialLink L N o),
      ∑ c, |(Abelian.axialBlockAverage L N o)ᵀ a c| ≤ C := by
  set d := Fintype.card ι
  have hκ := card_mul_two_div_one_sub_exp_pow_nonneg ι one_pos
  refine ⟨(2 * d * L + 3 * L) * Real.exp (1 * (2 * d * L + 2 * L)) *
    (d * (2 / (1 - Real.exp (-1))) ^ d), by positivity, fun N _ a ↦ ?_⟩
  refine sum_abs_apply_le_of_abs_apply_le
    (fun (a : Abelian.AxialLink L N o) (c : LatticeLink (ι → ZMod N) ι) ↦
      Real.exp (-(1 * torusDist a.1.site (torusBlockCenter L N c.site)))) (by positivity)
    (fun a c ↦ ?_)
    (fun a ↦ Abelian.sum_exp_neg_mul_torusDist_center_le (L := L) a.1.site one_pos) a
  rw [transpose_apply, torusDist_comm]
  exact Abelian.abs_axialBlockAverage_apply_le_exp zero_le_one c a

/-- Rows of the axial-gauge form `M = Dᵀ D + Tᵀ T`, uniformly in the torus size: its entries are
bounded with finite range (`Abelian.abs_axialForm_apply_le`, `Abelian.axialForm_apply_eq_zero`). -/
theorem exists_sum_abs_axialForm_apply_le (L : ℕ) [NeZero L] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (a : Abelian.AxialLink L N o),
      ∑ b, |Abelian.axialForm L N o a b| ≤ C := by
  set d := Fintype.card ι
  have he1 : (0 : ℝ) < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
    linarith
  set mM : ℝ := 16 * ((d : ℝ) ^ 2 * (Real.exp 1 * (2 / (1 - Real.exp (-1))) ^ d)) +
    (2 * d * L + 3 * L : ℝ) ^ 2 * (d * (Real.exp (2 * d * L + 2 * L) *
      (2 / (1 - Real.exp (-1))) ^ d))
  have hmM : 0 ≤ mM := by positivity
  set ρM : ℝ := 2 * (2 * d * L + 2 * L : ℝ) + 2
  have hκ := card_mul_two_div_one_sub_exp_pow_nonneg ι one_pos
  refine ⟨mM * Real.exp (1 * ρM) * (d * (2 / (1 - Real.exp (-1))) ^ d), by positivity,
    fun N _ a ↦ ?_⟩
  refine sum_abs_apply_le_of_abs_apply_le
    (fun a b : Abelian.AxialLink L N o ↦ Real.exp (-(1 * torusDist a.1.site b.1.site)))
    (by positivity) (fun i j ↦ ?_)
    (fun i ↦ Abelian.sum_exp_neg_mul_torusDist_axialLink_le i.1.site one_pos) a
  let _ : PseudoMetricSpace (ι → ZMod (L * N)) := torusPseudoMetricSpace (L * N)
  have h := norm_apply_le_exp_of_finiteRange (𝕜 := ℝ) (fun a : Abelian.AxialLink L N o ↦ a.1.site)
    (fun a : Abelian.AxialLink L N o ↦ a.1.site) (F := Abelian.axialForm L N o) hmM zero_le_one
    (fun i j ↦ by rw [Real.norm_eq_abs]; exact Abelian.abs_axialForm_apply_le i j)
    (fun i j hij ↦ by
      by_contra hfar
      exact hij (Abelian.axialForm_apply_eq_zero (lt_of_not_ge hfar))) i j
  rw [Real.norm_eq_abs] at h
  exact h

/-- Rows of `Dᵀ D = M - Tᵀ T`, uniformly in the torus size. -/
theorem exists_sum_abs_transpose_axialCurlMatrix_mul_self_apply_le (L : ℕ) [NeZero L] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (a : Abelian.AxialLink L N o),
      ∑ b, |((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) a b| ≤ C := by
  obtain ⟨CM, hCM, hM⟩ := exists_sum_abs_axialForm_apply_le (o := o) L
  obtain ⟨CT, hCT, hT⟩ := exists_sum_abs_axialBlockAverage_apply_le (o := o) L
  obtain ⟨CT', hCT', hT'⟩ := exists_sum_abs_transpose_axialBlockAverage_apply_le (o := o) L
  refine ⟨CM + CT' * CT, by positivity, fun N _ a ↦ ?_⟩
  rw [transpose_axialCurlMatrix_mul_self]
  calc _ ≤ ∑ b, (|Abelian.axialForm L N o a b| +
        |((Abelian.axialBlockAverage L N o)ᵀ * Abelian.axialBlockAverage L N o) a b|) :=
        Finset.sum_le_sum fun b _ ↦ by rw [Matrix.sub_apply]; exact abs_sub _ _
    _ = ∑ b, |Abelian.axialForm L N o a b| +
        ∑ b, |((Abelian.axialBlockAverage L N o)ᵀ * Abelian.axialBlockAverage L N o) a b| :=
        Finset.sum_add_distrib
    _ ≤ CM + CT' * CT := add_le_add (hM N a) (sum_abs_mul_apply_le hCT (hT' N) (hT N) a)

/-- **The inverse of the bordered matrix at the flat field is bounded in sup norms, uniformly in
the volume**: the solution `(Y, μ) = (H B + G ρ, Λ B + G' ρ)` of `T Y = B`,
`Dᵀ D Y - Tᵀ μ = ρ` (`axialBordered_iff`), with values in any real normed space, has
`‖Y‖, ‖μ‖ ≤ C (‖B‖ + ‖ρ‖)`, `C` depending on `d` and `L` only. -/
theorem exists_norm_axialBordered_le (L : ℕ) [NeZero L] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] {A : Type*} [SeminormedAddCommGroup A]
      [NormedSpace ℝ A] (B : LatticeLink (ι → ZMod N) ι → A) (ρ : Abelian.AxialLink L N o → A),
      ‖matrixAct (abelianMinimizer L N o) B + matrixAct (axialGreen L N o) ρ‖ ≤
          C * (‖B‖ + ‖ρ‖) ∧
        ‖matrixAct (abelianMultiplier L N o) B + matrixAct (axialGreenMultiplier L N o) ρ‖ ≤
          C * (‖B‖ + ‖ρ‖) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_sum_abs_minimizer_apply_le L ho ho'
  obtain ⟨C₂, hC₂, h₂⟩ := exists_sum_abs_axialGreen_apply_le L ho ho'
  obtain ⟨C₃, hC₃, h₃⟩ := exists_sum_abs_abelianMultiplier_apply_le L ho ho'
  obtain ⟨C₄, hC₄, h₄⟩ := exists_sum_abs_axialGreenMultiplier_apply_le L ho ho'
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, fun N _ A _ _ B ρ ↦ ⟨?_, ?_⟩⟩
  · refine (norm_add_le _ _).trans ?_
    have hB := norm_matrixAct_le hC₁ (h₁ N) B
    have hρ := norm_matrixAct_le hC₂ (h₂ N) ρ
    have := norm_nonneg B
    have := norm_nonneg ρ
    nlinarith
  · refine (norm_add_le _ _).trans ?_
    have hB := norm_matrixAct_le hC₃ (h₃ N) B
    have hρ := norm_matrixAct_le hC₄ (h₄ N) ρ
    have := norm_nonneg B
    have := norm_nonneg ρ
    nlinarith

end Bounds

end LatticeGauge
