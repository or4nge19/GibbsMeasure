/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.RCLike.Basic

/-!
# Hölder quotients of vector fields as matrices

For a type `Q` of pairs of sites with endpoints `fst q`, `snd q : V`, separations `d q > 0` and
phases `U q`, the **Hölder quotient** of a field `v : V × s → 𝕜` (`s` the spin components) is

  `(δ v)(q, σ) = (U q v(snd q, σ) - v(fst q, σ)) / d q ^ α`

(`Matrix.holderQuotient`, a matrix from `V × s` to `Q × s`; FBM1's covariant short quotient
`δ_{α,A}` with `U = U_A` the path phases). Its products with matrices and vectors are
`Matrix.holderQuotient_mul_apply` and `Matrix.holderQuotient_mulVec_apply`; changing the phases
changes it by the evaluation at the second point weighted by `(U - U')/d^α`
(`Matrix.holderQuotient_sub_holderQuotient_mul_apply`).

**Small perturbations** (FBM1 Proposition 3.2, the Hölder bound). In row norms weighted by
`w` on the sites and `w'` from the pairs (`w' ≤ w' w`, and `w'(q, b) ≤ K w(snd q, b)`), if
`‖V‖_w ‖F⁻¹‖_w ≤ 1/2` and `|U - 1| ≤ θ d^α` then
`‖δ_U (F + V)⁻¹‖_{w'} ≤ 2 ‖δ_1 F⁻¹‖_{w'} + 2 θ K ‖F⁻¹‖_w`
(`Matrix.weightedRowNorm_holderQuotient_mul_inv_add_le`): the resolvent identity
`(F + V)⁻¹ = F⁻¹ - F⁻¹ V (F + V)⁻¹` for the first term and the evaluation at the second point for
the change of phases.

## References

* FBM1: *Chamber fermion locality and local integration*, §1 (the short quotients and the row
  norms) and §3.2, Proposition 3.2.
-/

@[expose] public section

open Finset
open scoped NNReal

namespace Matrix

variable {Q V s n 𝕜 : Type*} [Fintype V] [Fintype s] [DecidableEq V] [DecidableEq s] [RCLike 𝕜]

/-- **The Hölder quotient** `(δ v)(q, σ) = (U q v(snd q, σ) - v(fst q, σ)) / d q ^ α` of fields over
`V × s` along the pairs `q : Q`. -/
noncomputable def holderQuotient (fst snd : Q → V) (d : Q → ℝ) (α : ℝ) (U : Q → 𝕜) :
    Matrix (Q × s) (V × s) 𝕜 :=
  of fun q b ↦ ((if b = (snd q.1, q.2) then U q.1 else 0) -
    (if b = (fst q.1, q.2) then 1 else 0)) / ((d q.1 ^ α : ℝ) : 𝕜)

/-- The Hölder quotient of the columns of a matrix. -/
theorem holderQuotient_mul_apply (fst snd : Q → V) (d : Q → ℝ) (α : ℝ) (U : Q → 𝕜)
    (A : Matrix (V × s) n 𝕜) (q : Q × s) (b : n) :
    (holderQuotient (s := s) fst snd d α U * A) q b =
      (U q.1 * A (snd q.1, q.2) b - A (fst q.1, q.2) b) / ((d q.1 ^ α : ℝ) : 𝕜) := by
  simp only [holderQuotient, mul_apply, of_apply, sub_div, sub_mul, sum_sub_distrib, ite_div,
    zero_div, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  ring

/-- The Hölder quotient of a vector. -/
theorem holderQuotient_mulVec_apply (fst snd : Q → V) (d : Q → ℝ) (α : ℝ) (U : Q → 𝕜)
    (v : V × s → 𝕜) (q : Q × s) :
    (holderQuotient (s := s) fst snd d α U *ᵥ v) q =
      (U q.1 * v (snd q.1, q.2) - v (fst q.1, q.2)) / ((d q.1 ^ α : ℝ) : 𝕜) := by
  simp only [holderQuotient, mulVec, dotProduct, of_apply, sub_div, sub_mul, sum_sub_distrib,
    ite_div, zero_div, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  ring

/-- **Changing the phases** changes the Hölder quotient by the evaluation at the second point,
weighted by `(U - U') / d^α`. -/
theorem holderQuotient_sub_holderQuotient_mul_apply (fst snd : Q → V) (d : Q → ℝ) (α : ℝ)
    (U U' : Q → 𝕜) (A : Matrix (V × s) n 𝕜) (q : Q × s) (b : n) :
    ((holderQuotient (s := s) fst snd d α U - holderQuotient (s := s) fst snd d α U') * A) q b =
      (U q.1 - U' q.1) * A (snd q.1, q.2) b / ((d q.1 ^ α : ℝ) : 𝕜) := by
  rw [Matrix.sub_mul, sub_apply, holderQuotient_mul_apply, holderQuotient_mul_apply]
  ring

/-! ### Small perturbations -/

section Perturbation

variable [Fintype Q] {w : V × s → V × s → ℝ≥0} {w' : Q × s → V × s → ℝ≥0}

/-- **The change of phases in the weighted row norm**: if `|U - U'| ≤ θ d^α` on the pairs and
`w'(q, b) ≤ K w(snd q, b)`, then `‖(δ_U - δ_{U'}) A‖_{w'} ≤ θ K ‖A‖_w`. -/
theorem weightedRowNorm_holderQuotient_sub_mul_le {fst snd : Q → V} {d : Q → ℝ} {α : ℝ}
    (hd : ∀ q, 0 < d q) {U U' : Q → 𝕜} {θ K : ℝ≥0}
    (hU : ∀ q, ‖U q - U' q‖ ≤ θ * d q ^ α)
    (hK : ∀ q b, w' q b ≤ K * w (snd q.1, q.2) b) (A : Matrix (V × s) (V × s) 𝕜) :
    weightedRowNorm w' ((holderQuotient (s := s) fst snd d α U -
        holderQuotient (s := s) fst snd d α U') * A) ≤ θ * K * weightedRowNorm w A := by
  refine weightedRowNorm_le_iff.2 fun q ↦ ?_
  have hentry : ∀ b, ‖((holderQuotient (s := s) fst snd d α U -
      holderQuotient (s := s) fst snd d α U') * A) q b‖₊ ≤ θ * ‖A (snd q.1, q.2) b‖₊ :=
    fun b ↦ by
    rw [holderQuotient_sub_holderQuotient_mul_apply, ← NNReal.coe_le_coe, coe_nnnorm,
      NNReal.coe_mul, coe_nnnorm, norm_div, norm_mul, RCLike.norm_ofReal,
      abs_of_pos (Real.rpow_pos_of_pos (hd q.1) α)]
    have hpos := Real.rpow_pos_of_pos (hd q.1) α
    rw [div_le_iff₀ hpos]
    calc ‖U q.1 - U' q.1‖ * ‖A (snd q.1, q.2) b‖ ≤ θ * d q.1 ^ α * ‖A (snd q.1, q.2) b‖ :=
          mul_le_mul_of_nonneg_right (hU q.1) (norm_nonneg _)
      _ = θ * ‖A (snd q.1, q.2) b‖ * d q.1 ^ α := by ring
  calc ∑ b, w' q b * ‖((holderQuotient (s := s) fst snd d α U -
        holderQuotient (s := s) fst snd d α U') * A) q b‖₊
      ≤ ∑ b, K * w (snd q.1, q.2) b * (θ * ‖A (snd q.1, q.2) b‖₊) :=
        sum_le_sum fun b _ ↦ mul_le_mul' (hK q b) (hentry b)
    _ = θ * K * ∑ b, w (snd q.1, q.2) b * ‖A (snd q.1, q.2) b‖₊ := by
        rw [mul_sum]
        exact sum_congr rfl fun b _ ↦ by ring
    _ ≤ θ * K * weightedRowNorm w A := mul_le_mul_of_nonneg_left (sum_le_weightedRowNorm _) zero_le

/-- **FBM1 Proposition 3.2, the Hölder bound, abstract form**: for a perturbation `V` of `F` with
`‖V‖_w ‖F⁻¹‖_w ≤ 1/2`, weights with `w' ≤ w' w`, `w ≤ w w`, `w'(q, b) ≤ K w(snd q, b)` and phases
with `|U - 1| ≤ θ d^α`, `‖δ_U (F + V)⁻¹‖_{w'} ≤ 2 ‖δ_1 F⁻¹‖_{w'} + 2 θ K ‖F⁻¹‖_w`. -/
theorem weightedRowNorm_holderQuotient_mul_inv_add_le (hw0 : ∀ i j, w i j ≠ 0)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) (hw' : ∀ q b c, w' q c ≤ w' q b * w b c)
    {fst snd : Q → V} {d : Q → ℝ} {α : ℝ} (hd : ∀ q, 0 < d q) {U : Q → 𝕜} {θ K : ℝ≥0}
    (hU : ∀ q, ‖U q - 1‖ ≤ θ * d q ^ α) (hK : ∀ q b, w' q b ≤ K * w (snd q.1, q.2) b)
    {F V : Matrix (V × s) (V × s) 𝕜} (hF : IsUnit F.det)
    (hV : weightedRowNorm w V * weightedRowNorm w F⁻¹ ≤ 1 / 2) :
    IsUnit (F + V).det ∧
      weightedRowNorm w' (holderQuotient (s := s) fst snd d α U * (F + V)⁻¹) ≤
        2 * weightedRowNorm w' (holderQuotient (s := s) fst snd d α 1 * F⁻¹) +
          2 * θ * K * weightedRowNorm w F⁻¹ := by
  have hFu : IsUnit F := (isUnit_iff_isUnit_det F).2 hF
  obtain ⟨hFV, hN⟩ := isUnit_add_and_weightedRowNorm_ringInverse_add_le hw0 hw hFu
    (C := weightedRowNorm w F⁻¹) (η := weightedRowNorm w V)
    (by rw [nonsing_inv_eq_ringInverse]) le_rfl hV
  rw [← nonsing_inv_eq_ringInverse] at hN
  have hFVd : IsUnit (F + V).det := (isUnit_iff_isUnit_det _).1 hFV
  refine ⟨hFVd, ?_⟩
  -- the resolvent identity `(F + V)⁻¹ = F⁻¹ - F⁻¹ V (F + V)⁻¹`
  have hres : (F + V)⁻¹ = F⁻¹ - F⁻¹ * V * (F + V)⁻¹ := by
    have h1 : F⁻¹ * (F + V) * (F + V)⁻¹ = F⁻¹ := by
      rw [Matrix.mul_assoc, mul_nonsing_inv _ hFVd, Matrix.mul_one]
    rw [Matrix.mul_add, nonsing_inv_mul _ hF, Matrix.add_mul, Matrix.one_mul] at h1
    exact eq_sub_of_add_eq h1
  set δ₁ := holderQuotient (s := s) fst snd d α (1 : Q → 𝕜)
  set δU := holderQuotient (s := s) fst snd d α U
  have e1 : δ₁ * (F + V)⁻¹ = δ₁ * F⁻¹ - δ₁ * F⁻¹ * (V * (F + V)⁻¹) := by
    conv_lhs => rw [hres]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
  have e : δU * (F + V)⁻¹ = δ₁ * F⁻¹ - δ₁ * F⁻¹ * (V * (F + V)⁻¹) +
      (δU - δ₁) * (F + V)⁻¹ := by
    rw [← e1, Matrix.sub_mul]
    abel
  rw [e]
  have h1 := weightedRowNorm_mul_le hw' (δ₁ * F⁻¹) (V * (F + V)⁻¹)
  have h2 := weightedRowNorm_mul_le hw V (F + V)⁻¹
  have h3 := weightedRowNorm_holderQuotient_sub_mul_le (fst := fst) (snd := snd) (α := α) hd
    (U' := 1) (by simpa using hU) hK (F + V)⁻¹
  calc weightedRowNorm w' (δ₁ * F⁻¹ - δ₁ * F⁻¹ * (V * (F + V)⁻¹) + (δU - δ₁) * (F + V)⁻¹)
      ≤ weightedRowNorm w' (δ₁ * F⁻¹) +
          weightedRowNorm w' (δ₁ * F⁻¹) * (weightedRowNorm w V * (2 * weightedRowNorm w F⁻¹)) +
          θ * K * (2 * weightedRowNorm w F⁻¹) :=
        (weightedRowNorm_add_le.trans (add_le_add weightedRowNorm_sub_le le_rfl)).trans
          (add_le_add (add_le_add le_rfl (h1.trans (mul_le_mul_of_nonneg_left (h2.trans
            (mul_le_mul_of_nonneg_left hN zero_le)) zero_le)))
            (h3.trans (mul_le_mul_of_nonneg_left hN zero_le)))
    _ ≤ weightedRowNorm w' (δ₁ * F⁻¹) + weightedRowNorm w' (δ₁ * F⁻¹) * 1 +
          θ * K * (2 * weightedRowNorm w F⁻¹) := by
        gcongr
        calc weightedRowNorm w V * (2 * weightedRowNorm w F⁻¹)
            = 2 * (weightedRowNorm w V * weightedRowNorm w F⁻¹) := by ring
          _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hV zero_le
          _ = 1 := by rw [mul_one_div, div_self two_ne_zero]
    _ = 2 * weightedRowNorm w' (δ₁ * F⁻¹) + 2 * θ * K * weightedRowNorm w F⁻¹ := by ring

end Perturbation

end Matrix
