/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Basic

/-!
# A congruent positive form minus a diagonal, at real vectors

For `Λ` positive semidefinite, `g` injective and real vectors `m`, `c`, the bilinear form of
`diag(m) (Λ - diag(d))_{g, g} diag(m)` at `c` has real part at least
`-∑ q, ‖m q‖² d (g q) ‖c q‖²`:
`Matrix.PosSemidef.neg_sum_le_re_dotProduct_diagonal_mul_submatrix_sub_mulVec`.
-/

@[expose] public section

open scoped ComplexOrder

namespace Matrix

variable {n o : Type*} [DecidableEq n] [Fintype o] [DecidableEq o]

/-- At real vectors the diagonal part of `diag(m) (Λ - diag(d))_{g, g} diag(m)` is read off
termwise and the congruent part `diag(m) Λ_{g, g} diag(m)` is nonnegative. -/
theorem PosSemidef.neg_sum_le_re_dotProduct_diagonal_mul_submatrix_sub_mulVec
    {Λ : Matrix n n ℂ} (hΛ : Λ.PosSemidef) (d : n → ℝ) {g : o → n} (hg : Function.Injective g)
    {m c : o → ℂ} (hm : ∀ q, starRingEnd ℂ (m q) = m q) (hc : ∀ q, starRingEnd ℂ (c q) = c q) :
    -∑ q, ‖m q‖ ^ 2 * d (g q) * ‖c q‖ ^ 2 ≤
      (c ⬝ᵥ ((diagonal m * (Λ - diagonal fun i ↦ (d i : ℂ)).submatrix g g * diagonal m) *ᵥ
        c)).re := by
  have hsub : (Λ - diagonal fun i ↦ (d i : ℂ)).submatrix g g =
      Λ.submatrix g g - diagonal fun q ↦ (d (g q) : ℂ) := by
    ext i j
    simp only [submatrix_apply, Matrix.sub_apply, diagonal_apply, hg.eq_iff]
  have hD : (diagonal m)ᴴ = diagonal m := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext hm)
  have hPS : (diagonal m * Λ.submatrix g g * diagonal m).PosSemidef := by
    have h := (hΛ.submatrix g).conjTranspose_mul_mul_same (diagonal m)
    rwa [hD] at h
  have h1 : 0 ≤ (c ⬝ᵥ ((diagonal m * Λ.submatrix g g * diagonal m) *ᵥ c)).re := by
    have h := hPS.dotProduct_mulVec_nonneg c
    have hsc : star c = c := funext hc
    rw [hsc] at h
    exact (Complex.le_def.1 h).1
  have hterm : ∀ q, (c q * (m q * (d (g q) : ℂ) * m q * c q)).re =
      ‖m q‖ ^ 2 * d (g q) * ‖c q‖ ^ 2 := fun q ↦ by
    obtain ⟨x, hx⟩ : ∃ x : ℝ, (x : ℂ) = c q := ⟨_, Complex.conj_eq_iff_re.1 (hc q)⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, (y : ℂ) = m q := ⟨_, Complex.conj_eq_iff_re.1 (hm q)⟩
    rw [← hx, ← hy]
    have e : (x : ℂ) * ((y : ℂ) * (d (g q) : ℂ) * (y : ℂ) * (x : ℂ)) =
        ((x * (y * d (g q) * y * x) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.ofReal_re]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have h2 : (c ⬝ᵥ ((diagonal m * diagonal (fun q ↦ (d (g q) : ℂ)) * diagonal m) *ᵥ c)).re =
      ∑ q, ‖m q‖ ^ 2 * d (g q) * ‖c q‖ ^ 2 := by
    simp only [diagonal_mul_diagonal, dotProduct, mulVec_diagonal]
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun q _ ↦ hterm q
  rw [hsub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, h2]
  linarith

end Matrix

/-- info:
'Matrix.PosSemidef.neg_sum_le_re_dotProduct_diagonal_mul_submatrix_sub_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosSemidef.neg_sum_le_re_dotProduct_diagonal_mul_submatrix_sub_mulVec
