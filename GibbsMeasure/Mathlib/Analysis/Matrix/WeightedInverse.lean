/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasWeighted

/-!
# The inverse of a matrix bounded below in a weighted norm

Let `A` be a matrix bounded below in a weighted norm, `∑ Γ ‖v‖² ≤ Re ⟨v, A v⟩` for every `v`, with
`Γ > 0`. Then `A` is invertible (`Matrix.isUnit_of_sum_mul_norm_sq_le`), and its inverse is bounded
from the dual norm `‖f‖²_{Γ⁻¹} = ∑ ‖f‖² / Γ`:

* `Matrix.sum_mul_norm_sq_le_and_re_star_dotProduct_le_of_mulVec_eq`: if `A u = f`, then
  `∑ Γ ‖u‖² ≤ ‖f‖²_{Γ⁻¹}` and `Re ⟨u, f⟩ ≤ ‖f‖²_{Γ⁻¹}`;
* `Matrix.re_star_dotProduct_inv_mulVec_le_of_weighted`: the energy of the inverse,
  `Re ⟨f, A⁻¹ f⟩ ≤ ‖f‖²_{Γ⁻¹}`;
* `Matrix.sum_mul_norm_inv_mulVec_sq_le_of_weighted`: the weighted norm of the inverse,
  `∑ Γ ‖A⁻¹ f‖² ≤ ‖f‖²_{Γ⁻¹}`;
* `Matrix.sum_norm_mulVec_inv_mulVec_sq_le_of_weighted`: a form dominated by `A`, `c ‖C v‖² ≤
  Re ⟨v, A v⟩`, is bounded on the inverse, `c ‖C A⁻¹ f‖² ≤ ‖f‖²_{Γ⁻¹}`.

With `Γ = (K ℓ²)⁻¹` (`ℓ` the scale) these are the Hilbert bounds of the Green operator
`G = Δ_a⁻¹` of T. Bałaban, CMP 99 (1985), 389, (3.27), from its coercivity
`∑ ℓ⁻² ‖A‖² ≤ K ⟨A, Δ_a A⟩`: `⟨f, G f⟩ ≤ K ∑ ℓ² ‖f‖²`, `∑ ℓ⁻² ‖G f‖² ≤ K² ∑ ℓ² ‖f‖²` and
`‖C G f‖² ≤ (K / c) ∑ ℓ² ‖f‖²`.
-/

@[expose] public section

open Finset RCLike

namespace Matrix

variable {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [RCLike 𝕜]

omit [DecidableEq ι] in
/-- **The solution of a weighted coercive system** `A u = f` has weighted norm and energy at most
`‖f‖²_{Γ⁻¹}`. -/
theorem sum_mul_norm_sq_le_and_re_star_dotProduct_le_of_mulVec_eq {A : Matrix ι ι 𝕜}
    {Γ : ι → ℝ} (hΓ : ∀ x, 0 < Γ x) (hA : ∀ v, ∑ x, Γ x * ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    {u f : ι → 𝕜} (hu : A *ᵥ u = f) :
    ∑ x, Γ x * ‖u x‖ ^ 2 ≤ ∑ x, ‖f x‖ ^ 2 / Γ x ∧ re (star u ⬝ᵥ f) ≤ ∑ x, ‖f x‖ ^ 2 / Γ x := by
  set X := ∑ x, Γ x * ‖u x‖ ^ 2
  set F := ∑ x, ‖f x‖ ^ 2 / Γ x
  have hX : 0 ≤ X := sum_nonneg fun x _ ↦ by have := hΓ x; positivity
  have hF : 0 ≤ F := sum_nonneg fun x _ ↦ by have := hΓ x; positivity
  have h1 : X ≤ re (star u ⬝ᵥ f) := by rw [← hu]; exact hA u
  have h2 : re (star u ⬝ᵥ f) ≤ Real.sqrt X * Real.sqrt F :=
    (re_le_norm _).trans ((norm_star_dotProduct_le_sum u f).trans
      (sum_norm_mul_norm_le_sqrt_mul_sqrt hΓ u f))
  have h3 : Real.sqrt X ≤ Real.sqrt F := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg X) with h0 | h0
    · rw [← h0]; exact Real.sqrt_nonneg _
    · have : Real.sqrt X * Real.sqrt X ≤ Real.sqrt F * Real.sqrt X := by
        rw [Real.mul_self_sqrt hX]; linarith
      exact le_of_mul_le_mul_right this h0
  have h4 : Real.sqrt X * Real.sqrt F ≤ F :=
    (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt hF).le
  exact ⟨by linarith, by linarith⟩

/-- The inverse of a weighted coercive matrix solves `A (A⁻¹ f) = f`. -/
theorem mulVec_inv_mulVec_of_weighted {A : Matrix ι ι 𝕜} {Γ : ι → ℝ} (hΓ : ∀ x, 0 < Γ x)
    (hA : ∀ v, ∑ x, Γ x * ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v))) (f : ι → 𝕜) :
    A *ᵥ (A⁻¹ *ᵥ f) = f := by
  rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1
    (isUnit_of_sum_mul_norm_sq_le hΓ hA)), one_mulVec]

/-- **The energy of the inverse**: `Re ⟨f, A⁻¹ f⟩ ≤ ∑ ‖f‖² / Γ`. -/
theorem re_star_dotProduct_inv_mulVec_le_of_weighted {A : Matrix ι ι 𝕜} {Γ : ι → ℝ}
    (hΓ : ∀ x, 0 < Γ x) (hA : ∀ v, ∑ x, Γ x * ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (f : ι → 𝕜) : re (star f ⬝ᵥ (A⁻¹ *ᵥ f)) ≤ ∑ x, ‖f x‖ ^ 2 / Γ x := by
  have h := (sum_mul_norm_sq_le_and_re_star_dotProduct_le_of_mulVec_eq hΓ hA
    (mulVec_inv_mulVec_of_weighted hΓ hA f)).2
  rwa [star_dotProduct, RCLike.star_def, conj_re] at h

/-- **The weighted norm of the inverse**: `∑ Γ ‖A⁻¹ f‖² ≤ ∑ ‖f‖² / Γ`. -/
theorem sum_mul_norm_inv_mulVec_sq_le_of_weighted {A : Matrix ι ι 𝕜} {Γ : ι → ℝ}
    (hΓ : ∀ x, 0 < Γ x) (hA : ∀ v, ∑ x, Γ x * ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (f : ι → 𝕜) : ∑ x, Γ x * ‖(A⁻¹ *ᵥ f) x‖ ^ 2 ≤ ∑ x, ‖f x‖ ^ 2 / Γ x :=
  (sum_mul_norm_sq_le_and_re_star_dotProduct_le_of_mulVec_eq hΓ hA
    (mulVec_inv_mulVec_of_weighted hΓ hA f)).1

/-- **A form dominated by `A` on the inverse**: if `c ‖C v‖² ≤ Re ⟨v, A v⟩` for every `v`, then
`c ‖C A⁻¹ f‖² ≤ ∑ ‖f‖² / Γ`. -/
theorem sum_norm_mulVec_inv_mulVec_sq_le_of_weighted {A : Matrix ι ι 𝕜} {Γ : ι → ℝ}
    (hΓ : ∀ x, 0 < Γ x) (hA : ∀ v, ∑ x, Γ x * ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    {C : Matrix κ ι 𝕜} {c : ℝ} (hC : ∀ v, c * ∑ p, ‖(C *ᵥ v) p‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (f : ι → 𝕜) : c * ∑ p, ‖(C *ᵥ (A⁻¹ *ᵥ f)) p‖ ^ 2 ≤ ∑ x, ‖f x‖ ^ 2 / Γ x := by
  have hu := mulVec_inv_mulVec_of_weighted hΓ hA f
  refine (hC _).trans ?_
  rw [hu]
  exact (sum_mul_norm_sq_le_and_re_star_dotProduct_le_of_mulVec_eq hΓ hA hu).2

end Matrix
