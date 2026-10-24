/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.SchurTest

/-!
# Localization of a quadratic form by a quadratic partition of unity

For real cutoffs `h q` with `∑_q h_q(x)² = 1` and any matrix `K`,

`⟨v, K v⟩ = ∑_q ⟨h_q v, K (h_q v)⟩ + ½ ∑_{q, x, y} (h_q(x) - h_q(y))² v̄(x) K(x, y) v(y)`

(`Matrix.star_dotProduct_mulVec_eq_sum_localization`, the IMS localization formula), since
`∑_q h_q(x) h_q(y) = 1 - ½ ∑_q (h_q(x) - h_q(y))²`. Hence a form that is coercive with constant
`γ` on every localized vector `h_q v` is coercive with constant `γ - ½ D B` on all vectors, if
`∑_q (h_q(x) - h_q(y))² ≤ D` wherever `K(x, y) ≠ 0` and the absolute row and column sums of `K`
are at most `B` (`Matrix.re_star_dotProduct_mulVec_ge_of_localization`). Adding a far part of
Schur norm at most `F` costs `F` (`Matrix.re_star_dotProduct_mulVec_add_ge`).

This is the local coercivity step of [CA] `4.4:lem-local-coercivity` in the form of the research
note RS2 (1.12)–(1.12c): the one-cell bound `7γ*/8` on the near part, the localization error
`2^d c_h² r² B ℓ⁻² ≤ γ*/8` (cutoffs changing by `c_h / ℓ` per unit distance, at most `2^d` of them
nonzero at a bond, near range `r`), and the far part `γ*/8` give `5γ*/8`. The quadratic
partition with these properties on the torus is `LatticeGauge.cosCubePartition`.

Searched (pin `d13f23b7`): Mathlib has no localization formula for quadratic forms.

## References

* [CA] *Theorem 0: complete account*, `4.4:lem-local-coercivity`, `5.10:prop-m-freeness`.
-/

@[expose] public section

open Finset RCLike

namespace Matrix

variable {X Q 𝕜 : Type*} [Fintype X] [Fintype Q] [RCLike 𝕜]

/-- **The IMS localization formula** for a quadratic partition of unity `∑_q h_q(x)² = 1`:
`⟨v, K v⟩ = ∑_q ⟨h_q v, K (h_q v)⟩ + ½ ∑_{q, x, y} (h_q(x) - h_q(y))² v̄(x) K(x, y) v(y)`. -/
theorem star_dotProduct_mulVec_eq_sum_localization (K : Matrix X X 𝕜) (h : Q → X → ℝ)
    (hh : ∀ x, ∑ q, h q x ^ 2 = 1) (v : X → 𝕜) :
    star v ⬝ᵥ (K *ᵥ v) = ∑ q, star (fun x ↦ (h q x : 𝕜) * v x) ⬝ᵥ
        (K *ᵥ fun x ↦ (h q x : 𝕜) * v x) +
      2⁻¹ * ∑ q, ∑ x, ∑ y, (((h q x - h q y) ^ 2 : ℝ) : 𝕜) * (star (v x) * K x y * v y) := by
  have key (x y : X) : ∑ q, ((h q x : 𝕜) * (h q y : 𝕜)) +
      2⁻¹ * ∑ q, (((h q x - h q y) ^ 2 : ℝ) : 𝕜) = 1 := by
    have e : ∑ q, (h q x * h q y) + 2⁻¹ * ∑ q, (h q x - h q y) ^ 2 = 1 := by
      have e0 : ∑ q, (h q x * h q y) + 2⁻¹ * ∑ q, (h q x - h q y) ^ 2 =
          2⁻¹ * (∑ q, h q x ^ 2 + ∑ q, h q y ^ 2) := by
        calc ∑ q, (h q x * h q y) + 2⁻¹ * ∑ q, (h q x - h q y) ^ 2
            = ∑ q, (h q x * h q y + 2⁻¹ * (h q x - h q y) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
          _ = ∑ q, 2⁻¹ * (h q x ^ 2 + h q y ^ 2) :=
              Finset.sum_congr rfl fun q _ ↦ by ring
          _ = 2⁻¹ * (∑ q, h q x ^ 2 + ∑ q, h q y ^ 2) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [e0, hh, hh]
      norm_num
    have e' := congrArg (fun r : ℝ ↦ (r : 𝕜)) e
    push_cast at e' ⊢
    exact e'
  have hsum : ∀ x y, star (v x) * (K x y * v y) =
      ∑ q, (h q x : 𝕜) * star (v x) * (K x y * ((h q y : 𝕜) * v y)) +
        2⁻¹ * ∑ q, (((h q x - h q y) ^ 2 : ℝ) : 𝕜) * (star (v x) * K x y * v y) := by
    intro x y
    have hk := key x y
    have e1 : ∑ q, (h q x : 𝕜) * star (v x) * (K x y * ((h q y : 𝕜) * v y)) =
        (∑ q, ((h q x : 𝕜) * (h q y : 𝕜))) * (star (v x) * K x y * v y) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    have e2 : 2⁻¹ * ∑ q, (((h q x - h q y) ^ 2 : ℝ) : 𝕜) * (star (v x) * K x y * v y) =
        (2⁻¹ * ∑ q, (((h q x - h q y) ^ 2 : ℝ) : 𝕜)) * (star (v x) * K x y * v y) := by
      rw [mul_assoc (2⁻¹ : 𝕜), Finset.sum_mul]
    rw [e1, e2, ← add_mul, hk, one_mul, mul_assoc]
  have lhs : star v ⬝ᵥ (K *ᵥ v) = ∑ x, ∑ y, star (v x) * (K x y * v y) := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  have rhs1 : ∑ q, star (fun x ↦ (h q x : 𝕜) * v x) ⬝ᵥ (K *ᵥ fun x ↦ (h q x : 𝕜) * v x) =
      ∑ x, ∑ y, ∑ q, (h q x : 𝕜) * star (v x) * (K x y * ((h q y : 𝕜) * v y)) := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_mul', RCLike.star_def, conj_ofReal,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
  have rhs2 : ∑ q, ∑ x, ∑ y, (((h q x - h q y) ^ 2 : ℝ) : 𝕜) * (star (v x) * K x y * v y) =
      ∑ x, ∑ y, ∑ q, (((h q x - h q y) ^ 2 : ℝ) : 𝕜) * (star (v x) * K x y * v y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
  rw [lhs, rhs1, rhs2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ hsum x y

/-- The localized vectors carry the whole norm: `∑_q ‖h_q v‖² = ‖v‖²`. -/
theorem sum_sum_norm_ofReal_mul_sq (h : Q → X → ℝ) (hh : ∀ x, ∑ q, h q x ^ 2 = 1)
    (v : X → 𝕜) : ∑ q, ∑ x, ‖(h q x : 𝕜) * v x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [norm_mul, norm_ofReal, mul_pow, sq_abs, ← Finset.sum_mul, hh, one_mul]

/-- **The localization error**: if `∑_q (h_q(x) - h_q(y))² ≤ D` wherever `K(x, y) ≠ 0` and the
absolute row and column sums of `K` are at most `B`, the second term of the localization formula
is at most `½ D B ‖v‖²`. -/
theorem norm_localizationError_le (K : Matrix X X 𝕜) (h : Q → X → ℝ) {D B : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ x y, K x y ≠ 0 → ∑ q, (h q x - h q y) ^ 2 ≤ D) (hR : ∀ x, ∑ y, ‖K x y‖ ≤ B)
    (hC : ∀ y, ∑ x, ‖K x y‖ ≤ B) (v : X → 𝕜) :
    ‖2⁻¹ * ∑ q, ∑ x, ∑ y, (((h q x - h q y) ^ 2 : ℝ) : 𝕜) * (star (v x) * K x y * v y)‖ ≤
      2⁻¹ * D * B * ∑ x, ‖v x‖ ^ 2 := by
  have hswap : ∑ q, ∑ x, ∑ y, (((h q x - h q y) ^ 2 : ℝ) : 𝕜) * (star (v x) * K x y * v y) =
      ∑ x, ∑ y, ((∑ q, (h q x - h q y) ^ 2 : ℝ) : 𝕜) * (star (v x) * K x y * v y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ofReal_sum, Finset.sum_mul]
  have hpt (x y : X) : ‖((∑ q, (h q x - h q y) ^ 2 : ℝ) : 𝕜) * (star (v x) * K x y * v y)‖ ≤
      D * (‖K x y‖ * ((‖v x‖ ^ 2 + ‖v y‖ ^ 2) / 2)) := by
    by_cases hK : K x y = 0
    · simp only [hK, mul_zero, zero_mul, norm_zero]
      positivity
    have hs0 : 0 ≤ ∑ q, (h q x - h q y) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [norm_mul, norm_ofReal, abs_of_nonneg hs0, norm_mul, norm_mul, norm_star]
    have hamgm : ‖v x‖ * ‖v y‖ ≤ (‖v x‖ ^ 2 + ‖v y‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖v x‖ - ‖v y‖)]
    calc (∑ q, (h q x - h q y) ^ 2) * (‖v x‖ * ‖K x y‖ * ‖v y‖)
        ≤ D * (‖K x y‖ * (‖v x‖ * ‖v y‖)) := by
          rw [show ‖v x‖ * ‖K x y‖ * ‖v y‖ = ‖K x y‖ * (‖v x‖ * ‖v y‖) by ring]
          exact mul_le_mul_of_nonneg_right (hD x y hK) (by positivity)
      _ ≤ D * (‖K x y‖ * ((‖v x‖ ^ 2 + ‖v y‖ ^ 2) / 2)) := by gcongr
  have hmain : ‖∑ x, ∑ y, ((∑ q, (h q x - h q y) ^ 2 : ℝ) : 𝕜) * (star (v x) * K x y * v y)‖ ≤
      D * B * ∑ x, ‖v x‖ ^ 2 := by
    calc ‖∑ x, ∑ y, ((∑ q, (h q x - h q y) ^ 2 : ℝ) : 𝕜) * (star (v x) * K x y * v y)‖
        ≤ ∑ x, ∑ y, D * (‖K x y‖ * ((‖v x‖ ^ 2 + ‖v y‖ ^ 2) / 2)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ hpt x y))
      _ = D * 2⁻¹ * (∑ x, ∑ y, ‖K x y‖ * ‖v x‖ ^ 2 + ∑ x, ∑ y, ‖K x y‖ * ‖v y‖ ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ = D * 2⁻¹ * (∑ x, (∑ y, ‖K x y‖) * ‖v x‖ ^ 2 + ∑ y, (∑ x, ‖K x y‖) * ‖v y‖ ^ 2) := by
          rw [Finset.sum_comm (f := fun x y ↦ ‖K x y‖ * ‖v y‖ ^ 2)]
          simp only [Finset.sum_mul]
      _ ≤ D * 2⁻¹ * (∑ x, B * ‖v x‖ ^ 2 + ∑ y, B * ‖v y‖ ^ 2) := by
          have h1 : ∑ x, (∑ y, ‖K x y‖) * ‖v x‖ ^ 2 ≤ ∑ x, B * ‖v x‖ ^ 2 :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hR x) (sq_nonneg _)
          have h2 : ∑ y, (∑ x, ‖K x y‖) * ‖v y‖ ^ 2 ≤ ∑ y, B * ‖v y‖ ^ 2 :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hC y) (sq_nonneg _)
          have : 0 ≤ D * 2⁻¹ := by positivity
          nlinarith
      _ = D * B * ∑ x, ‖v x‖ ^ 2 := by rw [← Finset.mul_sum]; ring
  rw [hswap, norm_mul, norm_inv, RCLike.norm_ofNat]
  calc (2 : ℝ)⁻¹ * ‖∑ x, ∑ y, ((∑ q, (h q x - h q y) ^ 2 : ℝ) : 𝕜) *
        (star (v x) * K x y * v y)‖ ≤ 2⁻¹ * (D * B * ∑ x, ‖v x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ = 2⁻¹ * D * B * ∑ x, ‖v x‖ ^ 2 := by ring

/-- **Coercivity from local coercivity** ([CA] `4.4:lem-local-coercivity`, RS2 (1.12b)–(1.12c)):
if `Re ⟨h_q v, K (h_q v)⟩ ≥ γ ‖h_q v‖²` for every `q`, `∑_q (h_q(x) - h_q(y))² ≤ D` wherever
`K(x, y) ≠ 0`, and the absolute row and column sums of `K` are at most `B`, then
`Re ⟨v, K v⟩ ≥ (γ - ½ D B) ‖v‖²`. -/
theorem re_star_dotProduct_mulVec_ge_of_localization (K : Matrix X X 𝕜) (h : Q → X → ℝ)
    (hh : ∀ x, ∑ q, h q x ^ 2 = 1) {γ D B : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ x y, K x y ≠ 0 → ∑ q, (h q x - h q y) ^ 2 ≤ D) (hR : ∀ x, ∑ y, ‖K x y‖ ≤ B)
    (hC : ∀ y, ∑ x, ‖K x y‖ ≤ B) (v : X → 𝕜)
    (hloc : ∀ q, γ * ∑ x, ‖(h q x : 𝕜) * v x‖ ^ 2 ≤
      re (star (fun x ↦ (h q x : 𝕜) * v x) ⬝ᵥ (K *ᵥ fun x ↦ (h q x : 𝕜) * v x))) :
    (γ - 2⁻¹ * D * B) * ∑ x, ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (K *ᵥ v)) := by
  rw [star_dotProduct_mulVec_eq_sum_localization K h hh v, map_add, map_sum]
  have h1 : γ * ∑ x, ‖v x‖ ^ 2 ≤ ∑ q, re (star (fun x ↦ (h q x : 𝕜) * v x) ⬝ᵥ
      (K *ᵥ fun x ↦ (h q x : 𝕜) * v x)) := by
    rw [← sum_sum_norm_ofReal_mul_sq h hh v, Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ ↦ hloc q
  have h2 := norm_localizationError_le K h hD0 hD hR hC v
  have h3 := (RCLike.re_le_norm (2⁻¹ * ∑ q, ∑ x, ∑ y,
    (((h q x - h q y) ^ 2 : ℝ) : 𝕜) * (star (v x) * K x y * v y)))
  have h4 := neg_le_of_abs_le ((RCLike.abs_re_le_norm _).trans h2)
  linarith

/-- **Adding a far part** of absolute row sums at most `R` and column sums at most `C` lowers a
coercivity constant by at most `√(R C)`. -/
theorem re_star_dotProduct_mulVec_add_ge {A F : Matrix X X 𝕜} {γ R C : ℝ} (v : X → 𝕜)
    (hA : γ * ∑ x, ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v))) (hR0 : 0 ≤ R)
    (hR : ∀ x, ∑ y, ‖F x y‖ ≤ R) (hC : ∀ y, ∑ x, ‖F x y‖ ≤ C) :
    (γ - Real.sqrt (R * C)) * ∑ x, ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ ((A + F) *ᵥ v)) := by
  rw [add_mulVec, dotProduct_add, map_add]
  have h := norm_star_dotProduct_mulVec_le_of_row_col_sum_le hR0 hR hC v
  have h' := neg_le_of_abs_le ((RCLike.abs_re_le_norm _).trans h)
  linarith

end Matrix
