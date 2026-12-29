/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.RingTheory.MvPolynomial.TruncatedJet
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The exponential polynomial and Cauchy's jet in the weighted coefficient norm

For polynomials in variables `t_c` with complex coefficients and the weighted `ℓ¹` norm
`‖P‖_r = ∑_α |P_α| r^{|α|}` (`MvPolynomial.weightedCoeffNorm`):

* `MvPolynomial.weightedCoeffNorm_C_mul_le` and `MvPolynomial.weightedCoeffNorm_pow_le`:
  `‖a P‖_r ≤ |a| ‖P‖_r` and `‖P^n‖_r ≤ ‖P‖_r^n`.
* `MvPolynomial.weightedCoeffNorm_sum_expPoly_le`: the polynomial `∑_{n<m} P^{n+1}/(n+1)!` of
  `e^P - 1` has `‖·‖_r ≤ 2 ‖P‖_r` when `‖P‖_r ≤ 1` (the partial sums of `e^a - 1` are below
  `e^a - 1 ≤ a + a² ≤ 2a`).
* `MvPolynomial.weightedCoeffNorm_sum_cauchyJet_le`: if `w` is holomorphic on the disc `|t| < R`,
  continuous on its closure and `|w| ≤ M` on its boundary, then for `2r ≤ R` the jet
  `∑_{j<m} w^{(j+1)}(0)/(j+1)! t_c^{j+1}` has `‖·‖_r ≤ M` (Cauchy's estimate,
  `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`, and `∑_{j ≥ 1} 2^{-j} ≤ 1`).
* `MvPolynomial.weightedCoeffNorm_sum_expPoly_cauchyJet_le` and
  `MvPolynomial.vars_sum_expPoly_cauchyJet_subset`: for `M ≤ 1` the exponential polynomial of that
  jet has `‖·‖_r ≤ 2M` and involves only `t_c`.

These are the bounds of a single-variable term `e^{w} - 1` of a jet expansion of a logarithm
(the singleton hypotheses of `MvPolynomial.norm_tensorFunctional_prod_mul_prod_one_add_le`).
-/

@[expose] public section

open Finset

namespace MvPolynomial

variable {σ : Type*}

/-- `‖a P‖_r ≤ |a| ‖P‖_r` for the weighted coefficient norm. -/
theorem weightedCoeffNorm_C_mul_le {r : ℝ} (hr : 0 ≤ r) (a : ℂ) (P : MvPolynomial σ ℂ) :
    weightedCoeffNorm r (C a * P) ≤ ‖a‖ * weightedCoeffNorm r P := by
  refine (weightedCoeffNorm_mul_le hr _ _).trans_eq ?_
  rw [C_apply, weightedCoeffNorm_monomial]
  simp

/-- `‖P^n‖_r ≤ ‖P‖_r^n` for the weighted coefficient norm. -/
theorem weightedCoeffNorm_pow_le {r : ℝ} (hr : 0 ≤ r) (P : MvPolynomial σ ℂ) (n : ℕ) :
    weightedCoeffNorm r (P ^ n) ≤ weightedCoeffNorm r P ^ n := by
  induction n with
  | zero => simp [weightedCoeffNorm_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (weightedCoeffNorm_mul_le hr _ _).trans
      (mul_le_mul_of_nonneg_right ih (weightedCoeffNorm_nonneg hr _))

/-- **The exponential polynomial**: for `‖P‖_r ≤ 1`, the polynomial `∑_{n<m} P^{n+1}/(n+1)!` of
`e^P - 1` has weighted coefficient norm at most `2 ‖P‖_r`. -/
theorem weightedCoeffNorm_sum_expPoly_le {r : ℝ} (hr : 0 ≤ r) (P : MvPolynomial σ ℂ)
    (hP : weightedCoeffNorm r P ≤ 1) (m : ℕ) :
    weightedCoeffNorm r (∑ n ∈ range m, C (((n + 1).factorial : ℂ)⁻¹) * P ^ (n + 1)) ≤
      2 * weightedCoeffNorm r P := by
  have ha0 : 0 ≤ weightedCoeffNorm r P := weightedCoeffNorm_nonneg hr P
  have hterm : ∀ n ∈ range m,
      weightedCoeffNorm r (C (((n + 1).factorial : ℂ)⁻¹) * P ^ (n + 1)) ≤
        weightedCoeffNorm r P ^ (n + 1) / ((n + 1).factorial : ℝ) := fun n _ ↦ by
    refine (weightedCoeffNorm_C_mul_le hr _ _).trans ?_
    rw [norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    gcongr
    exact weightedCoeffNorm_pow_le hr P (n + 1)
  have hs : ∑ i ∈ range (m + 1), weightedCoeffNorm r P ^ i / (i.factorial : ℝ) =
      ∑ n ∈ range m, weightedCoeffNorm r P ^ (n + 1) / ((n + 1).factorial : ℝ) + 1 := by
    rw [sum_range_succ']
    simp
  have hexp : ∑ n ∈ range m, weightedCoeffNorm r P ^ (n + 1) / ((n + 1).factorial : ℝ) ≤
      Real.exp (weightedCoeffNorm r P) - 1 := by
    have h := Real.sum_le_exp_of_nonneg ha0 (m + 1)
    linarith
  have hquad : Real.exp (weightedCoeffNorm r P) - 1 ≤ 2 * weightedCoeffNorm r P := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := weightedCoeffNorm r P)
      (by rw [abs_of_nonneg ha0]; exact hP)
    have h2 : Real.exp (weightedCoeffNorm r P) - 1 - weightedCoeffNorm r P ≤
        weightedCoeffNorm r P ^ 2 := (le_abs_self _).trans h
    nlinarith [mul_nonneg ha0 (sub_nonneg.2 hP)]
  calc weightedCoeffNorm r (∑ n ∈ range m, C (((n + 1).factorial : ℂ)⁻¹) * P ^ (n + 1))
      ≤ ∑ n ∈ range m, weightedCoeffNorm r (C (((n + 1).factorial : ℂ)⁻¹) * P ^ (n + 1)) :=
        weightedCoeffNorm_sum_le hr _ _
    _ ≤ ∑ n ∈ range m, weightedCoeffNorm r P ^ (n + 1) / ((n + 1).factorial : ℝ) :=
        sum_le_sum hterm
    _ ≤ Real.exp (weightedCoeffNorm r P) - 1 := hexp
    _ ≤ 2 * weightedCoeffNorm r P := hquad

/-- **Cauchy's estimate for the jet** in one variable `t_c`: if `w` is holomorphic on the disc
`|t| < R`, continuous on its closure and `|w| ≤ M` on its boundary, then for `0 ≤ r`, `2r ≤ R`
the jet `∑_{j<m} w^{(j+1)}(0)/(j+1)! t_c^{j+1}` has weighted coefficient norm at most `M`. -/
theorem weightedCoeffNorm_sum_cauchyJet_le (c : σ) {w : ℂ → ℂ} {R M r : ℝ} (hR : 0 < R)
    (hw : DiffContOnCl ℂ w (Metric.ball 0 R)) (hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖w z‖ ≤ M)
    (hr : 0 ≤ r) (hrR : 2 * r ≤ R) (m : ℕ) :
    weightedCoeffNorm r (∑ j ∈ range m, monomial (Finsupp.single c (j + 1))
      (iteratedDeriv (j + 1) w 0 / ((j + 1).factorial : ℂ))) ≤ M := by
  have hz : (R : ℂ) ∈ Metric.sphere (0 : ℂ) R := by
    rw [mem_sphere_iff_norm, sub_zero, Complex.norm_of_nonneg hR.le]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hz)
  have hterm : ∀ j ∈ range m,
      weightedCoeffNorm r (monomial (Finsupp.single c (j + 1))
        (iteratedDeriv (j + 1) w 0 / ((j + 1).factorial : ℂ))) ≤ M * (1 / 2) ^ (j + 1) := by
    intro j _
    rw [weightedCoeffNorm_monomial, Finsupp.degree_single, norm_div, Complex.norm_natCast]
    have hfact : (0 : ℝ) < ((j + 1).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
    have hD := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (j + 1) hR hw hM
    have h1 : ‖iteratedDeriv (j + 1) w 0‖ / ((j + 1).factorial : ℝ) ≤ M / R ^ (j + 1) := by
      rw [div_le_iff₀ hfact]
      calc ‖iteratedDeriv (j + 1) w 0‖ ≤ ((j + 1).factorial : ℝ) * M / R ^ (j + 1) := hD
        _ = M / R ^ (j + 1) * ((j + 1).factorial : ℝ) := by ring
    have h2 : r ^ (j + 1) ≤ R ^ (j + 1) * (1 / 2) ^ (j + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hr (by linarith) (j + 1)
    calc ‖iteratedDeriv (j + 1) w 0‖ / ((j + 1).factorial : ℝ) * r ^ (j + 1)
        ≤ M / R ^ (j + 1) * (R ^ (j + 1) * (1 / 2) ^ (j + 1)) :=
          mul_le_mul h1 h2 (pow_nonneg hr _) (div_nonneg hM0 (pow_nonneg hR.le _))
      _ = M * (1 / 2) ^ (j + 1) := by
          rw [← mul_assoc, div_mul_cancel₀ M (pow_ne_zero _ hR.ne')]
  have hgeom : 1 / 2 * ∑ j ∈ range m, (1 / 2 : ℝ) ^ j ≤ 1 := by
    have := sum_geometric_two_le m
    linarith
  calc weightedCoeffNorm r (∑ j ∈ range m, monomial (Finsupp.single c (j + 1))
        (iteratedDeriv (j + 1) w 0 / ((j + 1).factorial : ℂ)))
      ≤ ∑ j ∈ range m, weightedCoeffNorm r (monomial (Finsupp.single c (j + 1))
          (iteratedDeriv (j + 1) w 0 / ((j + 1).factorial : ℂ))) :=
        weightedCoeffNorm_sum_le hr _ _
    _ ≤ ∑ j ∈ range m, M * (1 / 2) ^ (j + 1) := sum_le_sum hterm
    _ = M * (1 / 2 * ∑ j ∈ range m, (1 / 2 : ℝ) ^ j) := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        ring
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hgeom hM0
    _ = M := mul_one M

/-- **The single-variable exponential term**: if `w` is holomorphic on `|t| < R`, continuous on
its closure and `|w| ≤ M ≤ 1` on its boundary, then for `0 ≤ r`, `2r ≤ R` the exponential
polynomial `∑_{n<m'} P^{n+1}/(n+1)!` of the jet `P = ∑_{j<m} w^{(j+1)}(0)/(j+1)! t_c^{j+1}` has
weighted coefficient norm at most `2M`. -/
theorem weightedCoeffNorm_sum_expPoly_cauchyJet_le (c : σ) {w : ℂ → ℂ} {R M r : ℝ} (hR : 0 < R)
    (hw : DiffContOnCl ℂ w (Metric.ball 0 R)) (hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖w z‖ ≤ M)
    (hM1 : M ≤ 1) (hr : 0 ≤ r) (hrR : 2 * r ≤ R) (m m' : ℕ) :
    weightedCoeffNorm r (∑ n ∈ range m', C (((n + 1).factorial : ℂ)⁻¹) *
      (∑ j ∈ range m, monomial (Finsupp.single c (j + 1))
        (iteratedDeriv (j + 1) w 0 / ((j + 1).factorial : ℂ))) ^ (n + 1)) ≤ 2 * M := by
  have h := weightedCoeffNorm_sum_cauchyJet_le c hR hw hM hr hrR m
  exact (weightedCoeffNorm_sum_expPoly_le hr _ (h.trans hM1) m').trans (by linarith)

/-- The exponential polynomial of the one-variable jet involves only `t_c`. -/
theorem vars_sum_expPoly_cauchyJet_subset (c : σ) (w : ℂ → ℂ) (m m' : ℕ) :
    (∑ n ∈ range m', C (((n + 1).factorial : ℂ)⁻¹) *
      (∑ j ∈ range m, monomial (Finsupp.single c (j + 1))
        (iteratedDeriv (j + 1) w 0 / ((j + 1).factorial : ℂ))) ^ (n + 1)).vars ⊆ {c} := by
  classical
  have hjet : (∑ j ∈ range m, monomial (Finsupp.single c (j + 1))
      (iteratedDeriv (j + 1) w 0 / ((j + 1).factorial : ℂ))).vars ⊆ {c} := by
    refine (vars_sum_subset _ _).trans ?_
    refine biUnion_subset.2 fun j _ ↦ ?_
    by_cases h0 : iteratedDeriv (j + 1) w 0 / ((j + 1).factorial : ℂ) = 0
    · rw [h0, monomial_zero, vars_0]
      exact empty_subset _
    · rw [vars_monomial h0]
      exact Finsupp.support_single_subset
  refine (vars_sum_subset _ _).trans ?_
  refine biUnion_subset.2 fun n _ ↦ ?_
  refine (vars_mul _ _).trans ?_
  rw [vars_C, empty_union]
  exact (vars_pow _ _).trans hjet

end MvPolynomial
