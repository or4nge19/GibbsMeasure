/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.Bloch
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Determinants in the Bloch decomposition

The Bloch coefficients form a linear equivalence. Under this equivalence a translation-invariant
matrix acts separately on each momentum through its Bloch symbol. Its determinant is the product
of their determinants, and its log-norm determinant is their sum at invertible matrices.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Kronecker

namespace ZMod

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M] {m : Type*}

/-- A Bloch wave has only its own Fourier mode. -/
theorem blochCoeff_blochWave (p q : ι → ZMod M) (c : m → ℂ) :
    blochCoeff (blochWave p c) q = if q = p then (M : ℂ) ^ Fintype.card ι • c else 0 := by
  funext i
  simp only [blochCoeff_apply, blochWave_apply, ← mul_assoc, ← sum_mul,
    sum_star_torusChar_mul_torusChar]
  split_ifs <;> simp

/-- The unnormalized Bloch transform, with inverse given by normalized Bloch-wave synthesis. -/
def blochEquiv : (((ι → ZMod M) × m) → ℂ) ≃ₗ[ℂ] ((ι → ZMod M) → m → ℂ) where
  toFun := blochCoeff
  invFun c := ((M : ℂ) ^ Fintype.card ι)⁻¹ • ∑ p, blochWave p (c p)
  map_add' v w := funext fun p ↦ blochCoeff_add v w p
  map_smul' z v := funext fun p ↦ blochCoeff_smul z v p
  left_inv v := by
    dsimp only
    rw [sum_blochWave_blochCoeff, inv_smul_smul₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne M))
  right_inv c := by
    funext p
    rw [blochCoeff_smul, blochCoeff_sum]
    simp only [blochCoeff_blochWave, sum_ite_eq, mem_univ, ite_true]
    rw [inv_smul_smul₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne M))

@[simp]
theorem blochEquiv_apply (v : ((ι → ZMod M) × m) → ℂ) : blochEquiv v = blochCoeff v := rfl

theorem blochEquiv_symm_apply (c : (ι → ZMod M) → m → ℂ) :
    blochEquiv.symm c = ((M : ℂ) ^ Fintype.card ι)⁻¹ • ∑ p, blochWave p (c p) := rfl

end ZMod

namespace Matrix

open ZMod

/-- A constant matrix on each site is translation invariant. -/
theorem isTorusInvariant_one_kronecker {ι m m' : Type*} {M : ℕ}
    [DecidableEq (ι → ZMod M)] (A : Matrix m m' ℂ) :
    ((1 : Matrix (ι → ZMod M) (ι → ZMod M) ℂ) ⊗ₖ A).IsTorusInvariant := by
  intro x y z i j
  simp [Matrix.one_apply]

/-- The Bloch symbol of a constant matrix on each site is that matrix. -/
theorem blochSymbol_one_kronecker {ι m m' : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} [NeZero M] (A : Matrix m m' ℂ) (p : ι → ZMod M) :
    ((1 : Matrix (ι → ZMod M) (ι → ZMod M) ℂ) ⊗ₖ A).blochSymbol p = A := by
  ext i j
  simp [blochSymbol_apply, Matrix.one_apply, torusChar_zero_right]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
  {m : Type*} [Fintype m] [DecidableEq m]
  {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) ℂ}

/-- Bloch conjugation is the coordinatewise action of the Bloch symbols. -/
theorem IsTorusInvariant.blochEquiv_conj (hT : T.IsTorusInvariant) :
    blochEquiv.conj T.toLin' =
      LinearMap.pi (fun p ↦ (T.blochSymbol p).toLin'.comp (LinearMap.proj p)) := by
  apply LinearMap.ext
  intro v
  funext p i
  change blochCoeff (T *ᵥ blochEquiv.symm v) p i = (T.blochSymbol p *ᵥ v p) i
  rw [hT.blochCoeff_mulVec]
  exact congrArg (fun c ↦ (T.blochSymbol p *ᵥ c p) i) (blochEquiv.apply_symm_apply v)

/-- The determinant of a translation-invariant matrix is the product of its Bloch determinants. -/
theorem IsTorusInvariant.det_eq_prod_blochSymbol (hT : T.IsTorusInvariant) :
    T.det = ∏ p, (T.blochSymbol p).det := by
  have h := LinearMap.det_conj T.toLin' (blochEquiv (ι := ι) (M := M) (m := m))
  change LinearMap.det (blochEquiv.conj T.toLin') = _ at h
  rw [hT.blochEquiv_conj, LinearMap.det_pi] at h
  simpa only [LinearMap.det_toLin'] using h.symm

/-- A translation-invariant matrix is invertible exactly when all its Bloch symbols are. -/
theorem IsTorusInvariant.isUnit_iff_forall_blochSymbol (hT : T.IsTorusInvariant) :
    IsUnit T ↔ ∀ p, IsUnit (T.blochSymbol p) := by
  simp only [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hT.det_eq_prod_blochSymbol,
    Finset.prod_ne_zero_iff, mem_univ, forall_const]

/-- The log-norm determinant is the sum of the fibre log-norm determinants. -/
theorem IsTorusInvariant.log_norm_det_eq_sum_blochSymbol (hT : T.IsTorusInvariant)
    (hdet : IsUnit T.det) :
    Real.log ‖T.det‖ = ∑ p, Real.log ‖(T.blochSymbol p).det‖ := by
  rw [hT.det_eq_prod_blochSymbol, norm_prod, Real.log_prod]
  intro p _
  exact norm_ne_zero_iff.mpr (hT.isUnit_det_blochSymbol hdet p).ne_zero

end Matrix
