/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConjInvariantForm
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.HermitianCoordinates
public import Mathlib.Analysis.Matrix.Order
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Hermitian bases for positive functionals

Conjugation makes the real pairing symmetric even for nontracial functionals.
-/

@[expose] public section

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Positivity fixes the sign and phase of the scalar relating the two traces. -/
theorem exists_pos_mul_trace_of_tracial (τ : Matrix n n ℂ →ₚ[ℂ] ℂ)
    (htr : ∀ X Y, τ (X * Y) = τ (Y * X)) (hτ : Nonempty n → τ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ X, τ X = c * X.trace := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, one_pos, fun X ↦ by rw [Subsingleton.elim X 0, map_zero, trace_zero, mul_zero]⟩
  obtain ⟨z, hz⟩ := exists_eq_mul_trace_of_conj_invariant τ.toLinearMap (by
    intro u hu X
    change τ (u * X * star u) = τ X
    rw [htr, ← Matrix.mul_assoc, mem_unitaryGroup_iff'.1 hu, Matrix.one_mul])
  change ∀ X, τ X = z * X.trace at hz
  have hn' : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp := map_nonneg τ (zero_le_one : (0 : Matrix n n ℂ) ≤ 1)
  rw [hz, trace_one] at hp
  simp only [Complex.nonneg_iff, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero, zero_add] at hp
  have he : (z.re : ℂ) = z := Complex.ext rfl
    ((mul_eq_zero.mp hp.2.symm).resolve_right hn'.ne').symm
  have hz0 := nonneg_of_mul_nonneg_left hp.1 hn'
  refine ⟨z.re, hz0.lt_of_ne ?_, fun X ↦ by rw [he, hz]⟩
  intro h
  apply hτ hn
  ext X
  rw [hz, ← he, ← h, Complex.ofReal_zero, zero_mul]
  rfl

/-- Normalize an orthogonal basis using strict positivity on Hermitian squares. -/
theorem exists_basis_selfAdjoint_of_pos (τ : Matrix n n ℂ →ₚ[ℂ] ℂ)
    (hτ : ∀ X : selfAdjoint (Matrix n n ℂ), X ≠ 0 → 0 < (τ ((X : Matrix n n ℂ) * X)).re) :
    ∃ B : Module.Basis (n × n) ℝ (selfAdjoint (Matrix n n ℂ)),
      ∀ p q, (τ ((B p : Matrix n n ℂ) * B q)).re = if p = q then 1 else 0 := by
  let t := Complex.reCLM.toLinearMap.comp (τ.toLinearMap.restrictScalars ℝ)
  let F : LinearMap.BilinForm ℝ (selfAdjoint (Matrix n n ℂ)) :=
    LinearMap.mk₂ ℝ (fun X Y ↦ t ((X : Matrix n n ℂ) * Y))
      (fun _ _ _ ↦ by simp [Matrix.add_mul])
      (fun _ _ _ ↦ by rw [selfAdjoint.val_smul, Matrix.smul_mul, map_smul])
      (fun _ _ _ ↦ by simp [Matrix.mul_add])
      (fun _ _ _ ↦ by rw [selfAdjoint.val_smul, Matrix.mul_smul, map_smul])
  have hs : LinearMap.IsSymm F := by
    refine ⟨fun X Y ↦ ?_⟩
    have h := map_star_of_forall_mul_star_nonneg τ
      (fun A ↦ map_nonneg τ (mul_star_self_nonneg A)) ((Y : Matrix n n ℂ) * X)
    rw [star_mul, show star (X : Matrix n n ℂ) = X from X.property,
      show star (Y : Matrix n n ℂ) = Y from Y.property] at h
    have hRe := congrArg Complex.re h
    exact hRe
  let : FiniteDimensional ℝ (selfAdjoint (Matrix n n ℂ)) :=
    FiniteDimensional.finiteDimensional_submodule (selfAdjoint.submodule ℝ (Matrix n n ℂ))
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  let := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  let e := v.indexEquiv (hermitianBasis (n := n))
  let b := v.reindex e
  have hd (i) : 0 < F (b i) (b i) := hτ _ (b.ne_zero i)
  let w := fun i ↦ (Real.sqrt (F (b i) (b i)))⁻¹
  have hw (i) : IsUnit (w i) := (inv_pos.mpr (Real.sqrt_pos.mpr (hd i))).ne'.isUnit
  refine ⟨b.isUnitSMul hw, fun i j ↦ ?_⟩
  change F (b.isUnitSMul hw i) (b.isUnitSMul hw j) = _
  rw [Module.Basis.isUnitSMul_apply, Module.Basis.isUnitSMul_apply,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
  split_ifs with h
  · subst j
    dsimp only [w]
    rw [← _root_.mul_assoc, ← mul_inv, Real.mul_self_sqrt (hd i).le]
    exact inv_mul_cancel₀ (hd i).ne'
  · have h₀ := LinearMap.isOrthoᵢ_def.mp hv (e.symm i) (e.symm j) (e.symm.injective.ne h)
    simp only [b, Module.Basis.reindex_apply, h₀, mul_zero]

/-- Rescale the ordinary trace on Hermitian squares. -/
theorem exists_basis_selfAdjoint_of_tracial (τ : Matrix n n ℂ →ₚ[ℂ] ℂ)
    (htr : ∀ X Y, τ (X * Y) = τ (Y * X)) (hτ : Nonempty n → τ ≠ 0) :
    ∃ B : Module.Basis (n × n) ℝ (selfAdjoint (Matrix n n ℂ)),
      ∀ p q, (τ ((B p : Matrix n n ℂ) * B q)).re = if p = q then 1 else 0 := by
  obtain ⟨c, hc, h⟩ := exists_pos_mul_trace_of_tracial τ htr hτ
  refine exists_basis_selfAdjoint_of_pos τ fun X hX ↦ ?_
  have hp : 0 < ((X : Matrix n n ℂ)ᴴ * X).trace :=
    lt_of_le_of_ne (posSemidef_conjTranspose_mul_self _).trace_nonneg
      fun hz ↦ hX (Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.mp hz.symm))
  rw [show (X : Matrix n n ℂ)ᴴ = X from X.property] at hp
  rw [h, ← Complex.real_smul, Complex.smul_re, smul_eq_mul]
  exact mul_pos hc (Complex.pos_iff.mp hp).1

end Matrix
