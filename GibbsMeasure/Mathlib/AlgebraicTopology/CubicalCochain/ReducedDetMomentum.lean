/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.TransverseDeterminant
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.Torus

/-!
# The reduced determinant of the scalar Laplacian of `(ℤ/M)^ι` in momentum space

The characters of the discrete torus `(ℤ/M)^ι` are the `x ↦ e_p(x) = ZMod.torusChar M p x`,
`p ∈ (ℤ/M)^ι` (`ZMod.torusAddCharEquiv`). At the unit steps `e_p(e_μ) = e^{2πi p_μ / M}`, so the
eigenvalue of the scalar Laplacian at `p` is `|ξ(p)|² = ∑_μ |e^{2πi p_μ / M} - 1|²
= ∑_μ 4 sin²(π p_μ / M)`, and

  `det′Δ₀ = ∏_{p ≠ 0} ∑_μ 4 sin²(π p_μ / M)` (`CubicalCochain.scalarReducedDet_pi_single`).
-/

@[expose] public section

open Finset
open scoped Real

namespace ZMod

variable {ι : Type*} [Fintype ι] {M : ℕ} [NeZero M]

/-- The character `e_p` of `(ℤ/M)^ι`, as an additive character. -/
noncomputable def torusAddChar (p : ι → ZMod M) : AddChar (ι → ZMod M) ℂ where
  toFun := torusChar M p
  map_zero_eq_one' := torusChar_zero_right p
  map_add_eq_mul' := torusChar_add_right p

@[simp] theorem torusAddChar_apply (p x : ι → ZMod M) : torusAddChar p x = torusChar M p x := rfl

theorem torusAddChar_zero : torusAddChar (0 : ι → ZMod M) = 0 := by
  ext x
  rw [torusAddChar_apply, torusChar_zero_left, AddChar.zero_apply]

theorem torusAddChar_injective :
    Function.Injective (torusAddChar (ι := ι) (M := M)) := by
  classical
  intro p q h
  have hpq : ∀ x, torusChar M q x = torusChar M p x := fun x ↦ by
    rw [← torusAddChar_apply, ← h, torusAddChar_apply]
  have h1 := sum_star_torusChar_mul_torusChar (M := M) p q
  simp only [hpq] at h1
  have h2 : ∑ x, star (torusChar M p x) * torusChar M p x = (M : ℂ) ^ Fintype.card ι := by
    rw [sum_star_torusChar_mul_torusChar]
    exact ite_eq_left rfl
  by_contra hne
  rw [h2, ite_eq_right hne] at h1
  exact pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne M)) h1

/-- **The momenta index the characters of `(ℤ/M)^ι`.** -/
noncomputable def torusAddCharEquiv [DecidableEq ι] : (ι → ZMod M) ≃ AddChar (ι → ZMod M) ℂ :=
  Equiv.ofBijective torusAddChar ((Fintype.bijective_iff_injective_and_card _).2
    ⟨torusAddChar_injective, AddChar.card_eq.symm⟩)

@[simp] theorem torusAddCharEquiv_apply [DecidableEq ι] (p : ι → ZMod M) :
    torusAddCharEquiv p = torusAddChar p := rfl

/-- `|e^{2πi k / M} - 1|² = 4 sin²(π k / M)`, `k` the representative in `[0, M)`. -/
theorem norm_zmod_one_sub_one_sq (k : ZMod M) :
    ‖((AddChar.zmod M k 1 : Circle) : ℂ) - 1‖ ^ 2 = 4 * Real.sin (π * k.val / M) ^ 2 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val k]
  rw [show ((k.val : ℕ) : ZMod M) = ((k.val : ℤ) : ZMod M) by simp,
    show (1 : ZMod M) = ((1 : ℤ) : ZMod M) by simp, AddChar.zmod_intCast, Circle.coe_exp,
    mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_two, Real.norm_eq_abs,
    mul_pow, sq_abs]
  push_cast
  rw [show 2 * π * ((k.val : ℝ) * 1 / M) / 2 = π * k.val / M by ring]
  ring

end ZMod

namespace CubicalCochain

/-- **`det′Δ₀` of the discrete torus `(ℤ/M)^ι` in momentum space**:
`det′Δ₀ = ∏_{p ≠ 0} ∑_μ 4 sin²(π p_μ / M)`. -/
theorem scalarReducedDet_pi_single {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (M : ℕ) [NeZero M] :
    scalarReducedDet (fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod M)) =
      ∏ p ∈ univ.erase (0 : ι → ZMod M), ∑ μ, 4 * Real.sin (π * (p μ).val / M) ^ 2 := by
  rw [scalarReducedDet]
  refine (prod_equiv ZMod.torusAddCharEquiv (fun p ↦ ?_) fun p _ ↦ ?_).symm
  · have h0 : ZMod.torusAddCharEquiv (0 : ι → ZMod M) = 0 := ZMod.torusAddChar_zero
    simp only [mem_erase, mem_univ, and_true, ne_eq]
    rw [← h0, ZMod.torusAddCharEquiv.injective.eq_iff]
  · refine sum_congr rfl fun μ _ ↦ ?_
    rw [ZMod.torusAddCharEquiv_apply, ZMod.torusAddChar_apply, ZMod.torusChar,
      ZMod.prod_zmod_pi_single, ZMod.norm_zmod_one_sub_one_sq]

end CubicalCochain
