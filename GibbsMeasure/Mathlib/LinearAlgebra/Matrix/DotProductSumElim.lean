/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Forms on the extension by zero of the second factor

For `w : α × κ₀ → ℂ`, its extension by zero to `α × (κ₀ ⊕ κ₁)` keeps the form `star v ⬝ᵥ w`
(`Matrix.star_dotProduct_sumElim`) and the weighted sums of squared norms over the first factor
(`Matrix.sum_mul_norm_sq_sumElim`), and the form of the compression of `H` to the first block is
the form of `H` on it (`Matrix.star_dotProduct_submatrix_mulVec_sumElim`);
`Matrix.star_dotProduct_conjTranspose_mul_mulVec` is `w* (Cᴴ C) w = ‖C w‖²` as a dot product.
-/

@[expose] public section

open Finset

namespace Matrix

section Extension

variable {α κ₀ κ₁ : Type*} [Fintype α] [Fintype κ₀] [Fintype κ₁]

/-- The extension by zero preserves the form `star v ⬝ᵥ w`. -/
theorem star_dotProduct_sumElim (v w : α × κ₀ → ℂ) :
    star (fun p : α × (κ₀ ⊕ κ₁) ↦ Sum.elim (fun a ↦ v (p.1, a)) (fun _ ↦ 0) p.2) ⬝ᵥ
        (fun p : α × (κ₀ ⊕ κ₁) ↦ Sum.elim (fun a ↦ w (p.1, a)) (fun _ ↦ 0) p.2) =
      star v ⬝ᵥ w := by
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, star_zero, zero_mul, sum_const_zero, add_zero]

/-- The form of the compression of `H` to the first block is the form of `H` on the extension by
zero. -/
theorem star_dotProduct_submatrix_mulVec_sumElim (H : Matrix (α × (κ₀ ⊕ κ₁)) (α × (κ₀ ⊕ κ₁)) ℂ)
    (w : α × κ₀ → ℂ) :
    star w ⬝ᵥ (H.submatrix (fun p : α × κ₀ ↦ (p.1, Sum.inl p.2))
        (fun p : α × κ₀ ↦ (p.1, Sum.inl p.2)) *ᵥ w) =
      star (fun p : α × (κ₀ ⊕ κ₁) ↦ Sum.elim (fun a ↦ w (p.1, a)) (fun _ ↦ 0) p.2) ⬝ᵥ
        (H *ᵥ fun p : α × (κ₀ ⊕ κ₁) ↦ Sum.elim (fun a ↦ w (p.1, a)) (fun _ ↦ 0) p.2) := by
  simp only [dotProduct, mulVec, submatrix_apply, Pi.star_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, star_zero, zero_mul, mul_zero,
    sum_const_zero, add_zero]

/-- The extension by zero preserves weighted sums of squared norms over the first factor. -/
theorem sum_mul_norm_sq_sumElim (c : α → ℝ) (w : α × κ₀ → ℂ) :
    ∑ p : α × (κ₀ ⊕ κ₁), c p.1 * ‖Sum.elim (fun a ↦ w (p.1, a)) (fun _ ↦ (0 : ℂ)) p.2‖ ^ 2 =
      ∑ p, c p.1 * ‖w p‖ ^ 2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    _root_.norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sum_const_zero, add_zero]

end Extension

/-- `w* (Cᴴ C) w = ‖C w‖²` as a dot product. -/
theorem star_dotProduct_conjTranspose_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℂ) (w : n → ℂ) :
    star w ⬝ᵥ ((Cᴴ * C) *ᵥ w) = star (C *ᵥ w) ⬝ᵥ (C *ᵥ w) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

end Matrix

/-- info:
'Matrix.star_dotProduct_sumElim' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.star_dotProduct_sumElim

/-- info:
'Matrix.star_dotProduct_submatrix_mulVec_sumElim' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.star_dotProduct_submatrix_mulVec_sumElim

/-- info:
'Matrix.sum_mul_norm_sq_sumElim' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_mul_norm_sq_sumElim

/-- info:
'Matrix.star_dotProduct_conjTranspose_mul_mulVec' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.star_dotProduct_conjTranspose_mul_mulVec
