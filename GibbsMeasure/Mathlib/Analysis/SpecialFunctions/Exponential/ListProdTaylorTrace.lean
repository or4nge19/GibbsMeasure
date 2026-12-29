/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.ListProdTaylor

/-!
# The cubic part of a product of exponentials under a complex trace

* `List.trace_expProdTaylor_four_sub_three_of_complex`: `τ ((T₄ - T₃) X) = τ (S³)/6 + τ (S C)/2`.
-/

@[expose] public section

namespace List

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- `trace_expProdTaylor_four_sub_three` for a `ℂ`-valued trace, `S = ∑ xᵢ`,
`C = f″(0) - S²`. -/
theorem trace_expProdTaylor_four_sub_three_of_complex (τ : 𝔸 →ₗ[ℝ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (X : List 𝔸) :
    τ (expProdTaylor 4 X - expProdTaylor 3 X) =
      τ (X.sum ^ 3) / 6 + τ (X.sum * (expProdDeriv₂ X - X.sum * X.sum)) / 2 := by
  have hre := trace_expProdTaylor_four_sub_three (Complex.reLm.comp τ)
    (fun a b ↦ by simp only [LinearMap.comp_apply, hτ a b]) X
  have him := trace_expProdTaylor_four_sub_three (Complex.imLm.comp τ)
    (fun a b ↦ by simp only [LinearMap.comp_apply, hτ a b]) X
  simp only [LinearMap.comp_apply, Complex.reLm_coe, Complex.imLm_coe] at hre him
  apply Complex.ext
  · simp only [Complex.add_re, Complex.div_ofNat_re]
    exact hre
  · simp only [Complex.add_im, Complex.div_ofNat_im]
    exact him

/-- For `‖c‖ = 1`, `‖∑ c • gᵢ‖ = ‖∑ gᵢ‖` and `∑ ‖c • gᵢ‖ = ∑ ‖gᵢ‖`. -/
theorem norm_sum_map_smul_of_norm_eq_one {𝕜 V : Type*} [NormedField 𝕜] [SeminormedAddCommGroup V]
    [NormedSpace 𝕜 V] {c : 𝕜} (hc : ‖c‖ = 1) (g : List V) :
    ‖(g.map (c • ·)).sum‖ = ‖g.sum‖ ∧ ((g.map (c • ·)).map (‖·‖)).sum = (g.map (‖·‖)).sum := by
  have e : (g.map (c • ·)).sum = c • g.sum := by
    induction g with
    | nil => simp
    | cons x g ih => rw [map_cons, sum_cons, sum_cons, ih, smul_add]
  refine ⟨by rw [e, norm_smul, hc, one_mul], ?_⟩
  rw [map_map]
  exact congrArg sum (map_congr_left fun x _ ↦ by
    simp only [Function.comp_apply, norm_smul, hc, one_mul])

/-! ### Axiom guards -/

/-- info: 'List.trace_expProdTaylor_four_sub_three_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_expProdTaylor_four_sub_three_of_complex

/-- info: 'List.norm_sum_map_smul_of_norm_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sum_map_smul_of_norm_eq_one

end List
