/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.Coeff
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMultiSeries
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Fourier coefficients of matrix-valued functions on the torus

For an integrable `Y : (ℝ/ℤ)^d → Matrix m n ℂ` (`L²` operator norm):

* `UnitAddTorus.integrable_matrix_apply`, `UnitAddTorus.mFourierCoeff_matrix_apply`: the entries
  are integrable and `Ŷ(k)_{ab} = (Y_{ab})^(k)`;
* `UnitAddTorus.mFourierCoeff_mul_left`, `UnitAddTorus.mFourierCoeff_mul_right`: for constant
  `A`, `(A Y)^ = A Ŷ` and `(Y A)^ = Ŷ A`;
* `UnitAddTorus.mFourierCoeff_diagonal_mFourier_mul`,
  `UnitAddTorus.mFourierCoeff_mul_diagonal_mFourier`: modulating the rows (columns) by characters
  `e^{2πi e_a · x}` shifts their coefficients, `(D_e Y)^(k)_{ab} = Ŷ(k - e_a)_{ab}`.

Searched (pin `d13f23b7`): `Mathlib/Analysis/Fourier/AddCircleMulti.lean` has no vector- or
matrix-valued coefficient algebra.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- As in `Mathlib/Analysis/Fourier/AddCircleMulti.lean`, the measure on `ℝ / ℤ` is the Haar
probability measure, so that `volume` on `UnitAddTorus d` is the one used by `mFourierCoeff`. -/
local instance measureSpaceUnitAddCircleMatrix : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

namespace UnitAddTorus

variable {d : Type*} [Fintype d] {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
  [DecidableEq n]

theorem mFourierCoeff_matrix_apply {Y : UnitAddTorus d → Matrix m n ℂ} (hY : Integrable Y)
    (k : d → ℤ) (a : m) (b : n) :
    mFourierCoeff Y k a b = mFourierCoeff (fun x ↦ Y x a b) k :=
  (mFourierCoeff_comp_continuousLinearMap
    (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ a b)) hY k).symm

theorem integrable_matrix_apply {Y : UnitAddTorus d → Matrix m n ℂ} (hY : Integrable Y)
    (a : m) (b : n) : Integrable fun x ↦ Y x a b :=
  (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ a b)).integrable_comp hY

/-- **Left multiplication by a constant matrix commutes with the coefficients.** -/
theorem mFourierCoeff_mul_left (A : Matrix l m ℂ) {Y : UnitAddTorus d → Matrix m n ℂ}
    (hY : Integrable Y) (k : d → ℤ) :
    mFourierCoeff (fun x ↦ A * Y x) k = A * mFourierCoeff Y k :=
  mFourierCoeff_comp_continuousLinearMap
    (LinearMap.toContinuousLinearMap (mulLeftLinearMap n ℂ A)) hY k

/-- **Right multiplication by a constant matrix commutes with the coefficients.** -/
theorem mFourierCoeff_mul_right [DecidableEq l] (A : Matrix n l ℂ)
    {Y : UnitAddTorus d → Matrix m n ℂ} (hY : Integrable Y) (k : d → ℤ) :
    mFourierCoeff (fun x ↦ Y x * A) k = mFourierCoeff Y k * A :=
  mFourierCoeff_comp_continuousLinearMap
    (LinearMap.toContinuousLinearMap (mulRightLinearMap m ℂ A)) hY k

theorem integrable_mul_left (A : Matrix l m ℂ) {Y : UnitAddTorus d → Matrix m n ℂ}
    (hY : Integrable Y) : Integrable fun x ↦ A * Y x :=
  (LinearMap.toContinuousLinearMap (mulLeftLinearMap n ℂ A)).integrable_comp hY

theorem integrable_mul_right [DecidableEq l] (A : Matrix n l ℂ) {Y : UnitAddTorus d → Matrix m n ℂ}
    (hY : Integrable Y) : Integrable fun x ↦ Y x * A :=
  (LinearMap.toContinuousLinearMap (mulRightLinearMap m ℂ A)).integrable_comp hY

theorem integrable_diagonal_mFourier_mul [DecidableEq m] (e : m → d → ℤ)
    {Y : UnitAddTorus d → Matrix m n ℂ} (hY : Integrable Y) :
    Integrable fun x ↦ diagonal (fun a ↦ mFourier (e a) x) * Y x := by
  have h : (fun x ↦ diagonal (fun a ↦ mFourier (e a) x) * Y x) =
      fun x ↦ ∑ a, mFourier (e a) x • (diagonal (Pi.single a (1 : ℂ)) * Y x) := by
    funext x
    ext i j
    simp [diagonal_mul, Matrix.sum_apply, Pi.single_apply]
  rw [h]
  exact integrable_finsetSum _ fun a _ ↦ integrable_mFourier_smul (integrable_mul_left _ hY) _

theorem integrable_mul_diagonal_mFourier (e : n → d → ℤ) {Y : UnitAddTorus d → Matrix m n ℂ}
    (hY : Integrable Y) : Integrable fun x ↦ Y x * diagonal (fun b ↦ mFourier (e b) x) := by
  have h : (fun x ↦ Y x * diagonal (fun b ↦ mFourier (e b) x)) =
      fun x ↦ ∑ b, mFourier (e b) x • (Y x * diagonal (Pi.single b (1 : ℂ))) := by
    funext x
    ext i j
    simp [mul_diagonal, Matrix.sum_apply, Pi.single_apply, mul_comm]
  rw [h]
  exact integrable_finsetSum _ fun b _ ↦ integrable_mFourier_smul (integrable_mul_right _ hY) _

/-- **Modulating the rows by characters shifts their coefficients**:
`(diag(e^{2πi e_a · x}) Y)^(k)_{ab} = Ŷ(k - e_a)_{ab}`. -/
theorem mFourierCoeff_diagonal_mFourier_mul [DecidableEq m] (e : m → d → ℤ)
    {Y : UnitAddTorus d → Matrix m n ℂ} (hY : Integrable Y) (k : d → ℤ) :
    mFourierCoeff (fun x ↦ diagonal (fun a ↦ mFourier (e a) x) * Y x) k =
      of fun a b ↦ mFourierCoeff Y (k - e a) a b := by
  ext a b
  rw [mFourierCoeff_matrix_apply (integrable_diagonal_mFourier_mul e hY), of_apply,
    mFourierCoeff_matrix_apply hY]
  simp only [diagonal_mul]
  exact mFourierCoeff_mFourier_smul (e a) k fun x ↦ Y x a b

/-- **Modulating the columns by characters shifts their coefficients**:
`(Y diag(e^{2πi e_b · x}))^(k)_{ab} = Ŷ(k - e_b)_{ab}`. -/
theorem mFourierCoeff_mul_diagonal_mFourier (e : n → d → ℤ) {Y : UnitAddTorus d → Matrix m n ℂ}
    (hY : Integrable Y) (k : d → ℤ) :
    mFourierCoeff (fun x ↦ Y x * diagonal (fun b ↦ mFourier (e b) x)) k =
      of fun a b ↦ mFourierCoeff Y (k - e b) a b := by
  ext a b
  rw [mFourierCoeff_matrix_apply (integrable_mul_diagonal_mFourier e hY), of_apply,
    mFourierCoeff_matrix_apply hY]
  simp only [mul_diagonal, mul_comm (Y _ a b)]
  exact mFourierCoeff_mFourier_smul (e b) k fun x ↦ Y x a b

end UnitAddTorus
