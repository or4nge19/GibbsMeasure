/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.RingTheory.MvPolynomial.TruncatedJetExp
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The single-cell term of the jet expansion at the compiled constant

WEAKER THAN THE PRINT, first: the singleton bound is `(2e + 3) e_*^{1/4-9ε}`, where the print has
`κ̄_1 = 6 e_*^{1/4-9ε}` (QED3.tex 31a47c5 l.19071, l.19300); it comes from the bound
`(e + 3/2) e_*^{1/4-9ε}` of the one-cell error at the compiled width
(`AffineSignedPerm.exists_norm_oneCellError_le_of_strip`), where the print has
`3 e_*^{1/4-9ε}`, and that bound on a whole circle of marks is a HYPOTHESIS here (the compiled
one-cell error is a bound at one mark per insertion). The polynomial is the exponential polynomial
of the jet of `w`; it is the jet of `e^w - 1` (the print's `k_{c}`, l.19280) through degree four
only when `w(0) = 0`, which is not composed here.

* `AbelianGauge.weightedCoeffNorm_singletonJet_le_of_oneCellError`: for `w` holomorphic on
  `|t| < R`, continuous on the closure, `|w| ≤ (e + 3/2) e_*^{1/4-9ε}` on `|t| = R` and the third
  stop inequality `e_*^{1/4-9ε} ≤ 1/8` (l.14837): for `2r ≤ R` the exponential polynomial of the
  jet has weighted coefficient norm at most `(2e + 3) e_*^{1/4-9ε}` and involves only `t_c` — the
  singleton hypotheses of `MvPolynomial.norm_tensorFunctional_prod_mul_prod_one_add_le` with
  `κ = (2e + 3) e_*^{1/4-9ε}`.
* `AbelianGauge.weightedCoeffNorm_sum_expPoly_cauchyJet_witness`: at `w = id`, `R = 1`, `M = 1`,
  `r = 1/2`, every hypothesis of `MvPolynomial.weightedCoeffNorm_sum_expPoly_cauchyJet_le`, the
  polynomial equal to `t_c` and its norm equal to `1/2`, not zero.

## References

* QED3.tex 31a47c5: l.14837, l.19071, l.19274–19305.
-/

@[expose] public section

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, first: the bound is `(2e + 3) e_*^{1/4-9ε}`, where the print has
`κ̄_1 = 6 e_*^{1/4-9ε}` (l.19071, l.19300), from `|w| ≤ (e + 3/2) e_*^{1/4-9ε}`, the constant of
`AffineSignedPerm.exists_norm_oneCellError_le_of_strip` where the print has `3 e_*^{1/4-9ε}`; a
REDUCTION on that bound on the whole circle `|t| = R` (the compiled one-cell error is a bound at
one mark per insertion; its composition on a circle is not made here); the polynomial is the
exponential polynomial of the jet of `w`, which is the jet of `e^w - 1` (the print's `k_{c}`,
l.19280) through degree four only when `w(0) = 0` (not composed here). **The single-cell term of
the jet expansion at the compiled constant** (eq:interacting-error-jets l.19299–19305, with
l.19286–19292 at one variable): if `w` is holomorphic on `|t| < R`, continuous on its closure,
bounded by `(e + 3/2) e_*^{1/4-9ε}` on `|t| = R`, and `e_*^{1/4-9ε} ≤ 1/8` (the third stop
inequality, l.14837), then for `0 ≤ r`, `2r ≤ R` the exponential polynomial of the jet has
weighted coefficient norm at most `(2e + 3) e_*^{1/4-9ε}` and involves only `t_c`. -/
theorem weightedCoeffNorm_singletonJet_le_of_oneCellError {σ : Type*} (c : σ) {w : ℂ → ℂ}
    {R r e ε : ℝ} (hR : 0 < R) (hw : DiffContOnCl ℂ w (Metric.ball 0 R))
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      ‖w z‖ ≤ (Real.exp 1 + 3 / 2) * e ^ (1 / 4 - 9 * ε))
    (hr : 0 ≤ r) (hrR : 2 * r ≤ R) (m m' : ℕ) :
    MvPolynomial.weightedCoeffNorm r
        (∑ n ∈ Finset.range m', MvPolynomial.C (((n + 1).factorial : ℂ)⁻¹) *
          (∑ j ∈ Finset.range m, MvPolynomial.monomial (Finsupp.single c (j + 1))
            (iteratedDeriv (j + 1) w 0 / ((j + 1).factorial : ℂ))) ^ (n + 1)) ≤
        (2 * Real.exp 1 + 3) * e ^ (1 / 4 - 9 * ε) ∧
      (∑ n ∈ Finset.range m', MvPolynomial.C (((n + 1).factorial : ℂ)⁻¹) *
          (∑ j ∈ Finset.range m, MvPolynomial.monomial (Finsupp.single c (j + 1))
            (iteratedDeriv (j + 1) w 0 / ((j + 1).factorial : ℂ))) ^ (n + 1)).vars ⊆ {c} := by
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hM1 : (Real.exp 1 + 3 / 2) * e ^ (1 / 4 - 9 * ε) ≤ 1 := by
    have h0 : 0 ≤ Real.exp 1 + 3 / 2 := by positivity
    calc (Real.exp 1 + 3 / 2) * e ^ (1 / 4 - 9 * ε) ≤ (Real.exp 1 + 3 / 2) * (1 / 8) :=
          mul_le_mul_of_nonneg_left hs₃ h0
      _ ≤ 1 := by linarith
  refine ⟨?_, MvPolynomial.vars_sum_expPoly_cauchyJet_subset c w m m'⟩
  calc _ ≤ 2 * ((Real.exp 1 + 3 / 2) * e ^ (1 / 4 - 9 * ε)) :=
        MvPolynomial.weightedCoeffNorm_sum_expPoly_cauchyJet_le c hR hw hM hM1 hr hrR m m'
    _ = (2 * Real.exp 1 + 3) * e ^ (1 / 4 - 9 * ε) := by ring

/-- **A witness of the single-variable exponential term at a displayed datum** (form (i): the
statement has no existential constants). At `w = id`, `R = 1`, `M = 1`, `r = 1/2` and the jet
lengths `m = m' = 1`, every hypothesis of `MvPolynomial.weightedCoeffNorm_sum_expPoly_cauchyJet_le`
holds (the first six conjuncts); the exponential polynomial of the jet IS the variable `t_c`; its
weighted coefficient norm is `1/2`, NOT ZERO (the datum `w = id` is not constant and makes the
left side of the bound non-trivial), and it is at most `2 M = 2`. -/
theorem weightedCoeffNorm_sum_expPoly_cauchyJet_witness {σ : Type*} (c : σ) :
    (0 : ℝ) < 1 ∧ DiffContOnCl ℂ (fun z : ℂ ↦ z) (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖(fun z : ℂ ↦ z) z‖ ≤ 1) ∧ (1 : ℝ) ≤ 1 ∧
      (0 : ℝ) ≤ 1 / 2 ∧ 2 * (1 / 2 : ℝ) ≤ 1 ∧
      (∑ n ∈ Finset.range 1, MvPolynomial.C (((n + 1).factorial : ℂ)⁻¹) *
          (∑ j ∈ Finset.range 1, MvPolynomial.monomial (Finsupp.single c (j + 1))
            (iteratedDeriv (j + 1) (fun z : ℂ ↦ z) 0 / ((j + 1).factorial : ℂ))) ^ (n + 1)) =
        MvPolynomial.X c ∧
      MvPolynomial.weightedCoeffNorm (1 / 2)
          (∑ n ∈ Finset.range 1, MvPolynomial.C (((n + 1).factorial : ℂ)⁻¹) *
            (∑ j ∈ Finset.range 1, MvPolynomial.monomial (Finsupp.single c (j + 1))
              (iteratedDeriv (j + 1) (fun z : ℂ ↦ z) 0 / ((j + 1).factorial : ℂ))) ^
                (n + 1)) = 1 / 2 ∧
      MvPolynomial.weightedCoeffNorm (1 / 2)
          (∑ n ∈ Finset.range 1, MvPolynomial.C (((n + 1).factorial : ℂ)⁻¹) *
            (∑ j ∈ Finset.range 1, MvPolynomial.monomial (Finsupp.single c (j + 1))
              (iteratedDeriv (j + 1) (fun z : ℂ ↦ z) 0 / ((j + 1).factorial : ℂ))) ^
                (n + 1)) ≤ 2 * 1 := by
  have hpoly : (∑ n ∈ Finset.range 1, MvPolynomial.C (((n + 1).factorial : ℂ)⁻¹) *
      (∑ j ∈ Finset.range 1, MvPolynomial.monomial (Finsupp.single c (j + 1))
        (iteratedDeriv (j + 1) (fun z : ℂ ↦ z) 0 / ((j + 1).factorial : ℂ))) ^ (n + 1)) =
      MvPolynomial.X c := by
    simp only [Finset.sum_range_one, zero_add, Nat.factorial_one, Nat.cast_one, inv_one, map_one,
      one_mul, pow_one, iteratedDeriv_one, deriv_id'', div_one]
    rfl
  have hnorm : MvPolynomial.weightedCoeffNorm (1 / 2) (MvPolynomial.X (R := ℂ) c) = 1 / 2 := by
    rw [MvPolynomial.X, MvPolynomial.weightedCoeffNorm_monomial, Finsupp.degree_single]
    norm_num
  refine ⟨one_pos, differentiable_id.diffContOnCl, fun z hz ↦ ?_, le_rfl, by norm_num,
    by norm_num, hpoly, ?_, ?_⟩
  · rw [mem_sphere_iff_norm, sub_zero] at hz
    exact hz.le
  · rw [hpoly, hnorm]
  · rw [hpoly, hnorm]
    norm_num

end AbelianGauge
