/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylor
public import Mathlib.Data.Finsupp.Interval

/-!
# Cauchy's estimate for a truncated jet on a polydisc

For `F : (ι → ℂ) → ℂ` holomorphic on the polydisc `∏ᵢ {|zᵢ| < rᵢ}`, continuous on its closure and
bounded by `K` on its distinguished boundary, the Taylor polynomial `T_m F` truncated to the
exponents `αᵢ ≤ d` in every variable has weighted coefficient norm at most
`K ∏ᵢ ∑_{j ≤ d} (ρ / rᵢ)^j` at every radius `ρ ≥ 0`: each coefficient obeys Cauchy's estimate
`|c_α| ∏ᵢ rᵢ^{αᵢ} ≤ K` (`norm_coeff_sum_taylor_mul_prod_pow_le`), and the truncation has its
exponents in `{0, …, d}`.

* `weightedCoeffNorm_sum_Icc_monomial_coeff_taylor_le`.
-/

@[expose] public section

open Finset Metric Set MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- **Cauchy's estimate for a truncated jet**: under the hypotheses of
`norm_coeff_sum_taylor_mul_prod_pow_le`, the truncation of the Taylor polynomial `T_m F` to the
exponents `αᵢ ≤ d` has `‖·‖_ρ ≤ K ∏ᵢ ∑_{j ≤ d} (ρ / rᵢ)^j` for `ρ ≥ 0`. -/
theorem weightedCoeffNorm_sum_Icc_monomial_coeff_taylor_le [DecidableEq ι] {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) {F : (ι → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (univ.pi fun i => ball 0 (r i)))
    (hFc : ContinuousOn F (univ.pi fun i => closedBall 0 (r i))) {K : ℝ}
    (hK : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = r i) → ‖F z‖ ≤ K) (m d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    weightedCoeffNorm ρ (∑ β ∈ Finset.Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : ι => d),
      monomial β ((∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)).coeff β)) ≤
      K * ∏ i, ∑ j ∈ range (d + 1), (ρ / r i) ^ j := by
  have hb := norm_coeff_sum_taylor_mul_prod_pow_le hr hF hFc hK m
  have hK0 : 0 ≤ K :=
    (mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ => pow_nonneg (hr i).le _)).trans (hb 0)
  have hcoeff : ∀ α : ι →₀ ℕ,
      (∑ β ∈ Finset.Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : ι => d),
        monomial β ((∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)).coeff β)).coeff α =
        if α ∈ Finset.Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : ι => d) then
          (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
            iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α
        else 0 := by
    intro α
    rw [coeff_sum (Finset.Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : ι => d))]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
  refine weightedCoeffNorm_le_mul_prod_sum hr hρ (fun α => ?_) (fun α hα i => ?_)
  · rw [hcoeff α]
    split_ifs
    · exact hb α
    · rw [norm_zero, zero_mul]
      exact hK0
  · have hmem : α ∈ Finset.Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : ι => d) := by
      by_contra h
      rw [MvPolynomial.mem_support_iff, hcoeff α, ite_eq_right h] at hα
      exact hα rfl
    rw [Finset.mem_Icc] at hmem
    have hi := Finsupp.le_def.1 hmem.2 i
    simp only [Finsupp.coe_equivFunOnFinite_symm] at hi
    exact Finset.mem_range.2 (by omega)
