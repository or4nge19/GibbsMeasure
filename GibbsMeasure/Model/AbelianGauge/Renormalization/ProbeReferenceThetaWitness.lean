/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylorMixedDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Witnesses of the identity of l.19363 and of the Taylor coefficient formula

QED3.tex 31a47c5, proof of thm:interacting-reference-error, l.19360–19363: the identity
`(Θ_m^{(0)})^{N_*} = |ℓ(Φ̊)|` reads the centred mixed derivative as the tensor functional of the
Taylor polynomial, through the Taylor coefficient as the mixed derivative over the factorials.

* `AbelianGauge.centeredMixedDeriv_exp_add_eq_tensorFunctional_sum_taylor`: the identity at
  `Φ(t) = e^{t_0 + t_1}`, `m = 2`, with the values `1` at `c = 2` and `0` at `c = 1`.
* `AbelianGauge.coeff_sum_taylor_exp_two_mul_add_eq_inv_prod_factorial_mul`: the coefficient
  formula at `F(z) = e^{2 z_0 + z_1}`, with the coefficients `2` at `2e_0 + e_1` and `1` at
  `e_0 + 2e_1`.
-/

@[expose] public section

open Finset MvPolynomial
open scoped ContDiff

namespace AbelianGauge

/-- THE KERNEL TEST, said first: the datum `Φ(t) = e^{t_0 + t_1}` is a product of one-variable
functions, so the identity at it is the product of two one-variable identities and does not see a
mixing of the two marks; at `c = 2` both sides are `(1 - 2)^2 = 1`, not zero (the values of each
`ℓ_c` at `j = 0` and at `j = m` both enter); at `c = 1 = (e^t)''(0)` both sides vanish, which sees
only the cancellation `ℓ_c(φ_0) = 0` of the free jet (l.19364).
**The identity `(Θ_m^{(0)})^{N_*} = |ℓ(Φ̊)|` of l.19363 at `Φ(t) = e^{t_0 + t_1}`, a WITNESS** of
`centeredMixedDeriv_eq_tensorFunctional_sum_taylor`: every hypothesis of that statement at the
displayed datum (`R = 1`, `f(x) = e^{x_0 + x_1}`, `m = 2`, `c = 2`, `l = [0, 1]`, `M = 4`) is a
conjunct; then the identity, the value `1` of its left side at `c = 2` and the value `0` at
`c = 1`. -/
theorem centeredMixedDeriv_exp_add_eq_tensorFunctional_sum_taylor :
    (0 : ℝ) < 1 ∧
      DifferentiableOn ℂ (fun z : Fin 2 → ℂ ↦ Complex.exp (z 0 + z 1))
        (Set.univ.pi fun _ ↦ Metric.ball (0 : ℂ) 1) ∧
      (∀ x : Fin 2 → ℝ, (∀ i, |x i| < 1) →
        (Real.exp (x 0 + x 1) : ℂ) =
          (fun z : Fin 2 → ℂ ↦ Complex.exp (z 0 + z 1)) fun i ↦ (x i : ℂ)) ∧
      [(0 : Fin 2), 1].Nodup ∧ (∀ i : Fin 2, i ∈ [(0 : Fin 2), 1]) ∧
      2 * Fintype.card (Fin 2) ≤ 4 ∧
      ((ProbabilityTheory.centeredMixedDeriv 2 2 [(0 : Fin 2), 1]
          (fun x : Fin 2 → ℝ ↦ Real.exp (x 0 + x 1)) : ℝ) : ℂ) =
        tensorFunctional
          (fun _ j ↦ (if j = 2 then ((Nat.factorial 2 : ℕ) : ℂ) else 0) -
            if j = 0 then ((2 : ℝ) : ℂ) else 0)
          (∑ k ∈ range (4 + 1), ∑ v : Fin k → Fin 2, C (((k.factorial : ℂ))⁻¹ *
            iteratedFDeriv ℂ k (fun z : Fin 2 → ℂ ↦ Complex.exp (z 0 + z 1)) 0
              (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)) ∧
      ProbabilityTheory.centeredMixedDeriv 2 2 [(0 : Fin 2), 1]
          (fun x : Fin 2 → ℝ ↦ Real.exp (x 0 + x 1)) = 1 ∧
      ProbabilityTheory.centeredMixedDeriv 2 1 [(0 : Fin 2), 1]
          (fun x : Fin 2 → ℝ ↦ Real.exp (x 0 + x 1)) = 0 := by
  have hΦ : DifferentiableOn ℂ (fun z : Fin 2 → ℂ ↦ Complex.exp (z 0 + z 1))
      (Set.univ.pi fun _ ↦ Metric.ball (0 : ℂ) 1) := by
    fun_prop
  have hf : ∀ x : Fin 2 → ℝ, (∀ i, |x i| < 1) →
      (Real.exp (x 0 + x 1) : ℂ) =
        (fun z : Fin 2 → ℂ ↦ Complex.exp (z 0 + z 1)) fun i ↦ (x i : ℂ) :=
    fun x _ ↦ by simp [Complex.ofReal_exp]
  have hl : [(0 : Fin 2), 1].Nodup := by decide
  have hlu : ∀ i : Fin 2, i ∈ [(0 : Fin 2), 1] := by decide
  have hM : 2 * Fintype.card (Fin 2) ≤ 4 := by simp
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hu0 : ∀ s t : ℝ, Function.update (Function.update (0 : Fin 2 → ℝ) 1 s) 0 t 0 = t :=
    fun s t ↦ Function.update_self _ _ _
  have hu1 : ∀ s t : ℝ, Function.update (Function.update (0 : Fin 2 → ℝ) 1 s) 0 t 1 = s :=
    fun s t ↦ by rw [Function.update_of_ne h10, Function.update_self]
  have he1 : ∀ t : ℝ, iteratedDeriv 2 (fun s : ℝ ↦ Real.exp (t + s)) 0 = Real.exp t := by
    intro t
    have h : (fun s : ℝ ↦ Real.exp (t + s)) = fun s ↦ Real.exp t * Real.exp s := by
      funext s
      rw [Real.exp_add]
    rw [h, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.exp_zero, mul_one]
  have he2 : ∀ c : ℝ, iteratedDeriv 2 (fun t : ℝ ↦ Real.exp t - c * Real.exp t) 0 = 1 - c := by
    intro c
    have h : (fun t : ℝ ↦ Real.exp t - c * Real.exp t) = fun t ↦ (1 - c) * Real.exp t := by
      funext t
      ring
    rw [h, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.exp_zero, mul_one]
  have hcmd : ∀ c : ℝ, ProbabilityTheory.centeredMixedDeriv 2 c [(0 : Fin 2), 1]
      (fun x : Fin 2 → ℝ ↦ Real.exp (x 0 + x 1)) = (1 - c) ^ 2 := by
    intro c
    simp only [ProbabilityTheory.centeredMixedDeriv, hu0, hu1, he1, add_zero, Real.exp_zero,
      he2]
    ring
  refine ⟨one_pos, hΦ, hf, hl, hlu, hM,
    centeredMixedDeriv_eq_tensorFunctional_sum_taylor one_pos hΦ hf 2 2 hl hlu hM, ?_, ?_⟩
  · rw [hcmd]
    norm_num
  · rw [hcmd]
    norm_num

/-- THE KERNEL TEST, said first: `F(z) = e^{2 z_0 + z_1}` is not symmetric in the marks; the
formula gives `2` at the exponent `2e_0 + e_1` and `1` at `e_0 + 2e_1`, so a reading of the
exponent of the word with the marks exchanged would be seen; the left side is not zero. At
`α = 2e_0 + e_1` both sides are `(2! 1!)⁻¹ D³F(0)(e_0, e_0, e_1) = 4/2 = 2`.
**The Taylor coefficient as the mixed derivative over the factorials at `F(z) = e^{2z_0 + z_1}`,
a WITNESS** of `coeff_sum_taylor_eq_inv_prod_factorial_mul` (the step "evaluating the
functionals on monomials" of l.19367–19369): every hypothesis of that statement at the displayed
datum (`F` analytic at `0`, `n = M = 3`, the word `w = (0, 0, 1)`) is a conjunct; then the formula,
`D³F(0)(e_0, e_0, e_1) = 4`, and the coefficients `2` at `2e_0 + e_1` and `1` at
`e_0 + 2e_1`. -/
theorem coeff_sum_taylor_exp_two_mul_add_eq_inv_prod_factorial_mul :
    ContDiffAt ℂ ω (fun z : Fin 2 → ℂ ↦ Complex.exp (2 * z 0 + z 1)) 0 ∧ (3 : ℕ) ≤ 3 ∧
      (∑ k ∈ range (3 + 1), ∑ v : Fin k → Fin 2, C (((k.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ k (fun z : Fin 2 → ℂ ↦ Complex.exp (2 * z 0 + z 1)) 0
            (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff
          (∑ l, Finsupp.single ((![0, 0, 1] : Fin 3 → Fin 2) l) 1) =
        (∏ i, (((∑ l, Finsupp.single ((![0, 0, 1] : Fin 3 → Fin 2) l) 1 : Fin 2 →₀ ℕ)
          i).factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ 3 (fun z : Fin 2 → ℂ ↦ Complex.exp (2 * z 0 + z 1)) 0
            (fun l ↦ Pi.single ((![0, 0, 1] : Fin 3 → Fin 2) l) 1) ∧
      iteratedFDeriv ℂ 3 (fun z : Fin 2 → ℂ ↦ Complex.exp (2 * z 0 + z 1)) 0
          (fun l ↦ Pi.single ((![0, 0, 1] : Fin 3 → Fin 2) l) 1) = 4 ∧
      (∑ k ∈ range (3 + 1), ∑ v : Fin k → Fin 2, C (((k.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ k (fun z : Fin 2 → ℂ ↦ Complex.exp (2 * z 0 + z 1)) 0
            (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff
          (∑ l, Finsupp.single ((![0, 0, 1] : Fin 3 → Fin 2) l) 1) = 2 ∧
      (∑ k ∈ range (3 + 1), ∑ v : Fin k → Fin 2, C (((k.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ k (fun z : Fin 2 → ℂ ↦ Complex.exp (2 * z 0 + z 1)) 0
            (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff
          (∑ l, Finsupp.single ((![0, 1, 1] : Fin 3 → Fin 2) l) 1) = 1 := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (Fin 2 → ℂ) →L[ℂ] ℂ, ∀ z, ℓ z = 2 * z 0 + z 1 :=
    ⟨(2 : ℂ) • (ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ) +
      (ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ), fun z ↦ by simp⟩
  have hFℓ : (fun z : Fin 2 → ℂ ↦ Complex.exp (2 * z 0 + z 1)) = Complex.exp ∘ ℓ := by
    funext z
    rw [Function.comp_apply, hℓ]
  have hFa : ContDiffAt ℂ ω (fun z : Fin 2 → ℂ ↦ Complex.exp (2 * z 0 + z 1)) 0 := by
    rw [hFℓ]
    exact (Complex.contDiff_exp.comp ℓ.contDiff).contDiffAt
  have hD : ∀ w : Fin 3 → Fin 2,
      iteratedFDeriv ℂ 3 (fun z : Fin 2 → ℂ ↦ Complex.exp (2 * z 0 + z 1)) 0
        (fun l ↦ Pi.single (w l) 1) = ∏ l, ℓ (Pi.single (w l) 1) := by
    intro w
    rw [hFℓ, ℓ.iteratedFDeriv_comp_right (Complex.contDiff_exp (n := ⊤)) 0 le_top,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_eq_iterate,
      Complex.iter_deriv_exp, map_zero, Complex.exp_zero, smul_eq_mul, mul_one]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h0 : ℓ (Pi.single 0 1) = 2 := by
    rw [hℓ]
    simp [h10]
  have h1 : ℓ (Pi.single 1 1) = 1 := by
    rw [hℓ]
    simp [h10.symm]
  have hc1 := coeff_sum_taylor_eq_inv_prod_factorial_mul hFa (le_refl 3)
    (![0, 0, 1] : Fin 3 → Fin 2)
  have hc2 := coeff_sum_taylor_eq_inv_prod_factorial_mul hFa (le_refl 3)
    (![0, 1, 1] : Fin 3 → Fin 2)
  refine ⟨hFa, le_rfl, hc1, ?_, ?_, ?_⟩
  · rw [hD]
    norm_num [Fin.prod_univ_three, h0, h1]
  · rw [hc1, hD]
    norm_num [Fin.prod_univ_two, Fin.prod_univ_three, Fin.sum_univ_three, Finsupp.single_apply,
      h0, h1, h10, h10.symm]
  · rw [hc2, hD]
    norm_num [Fin.prod_univ_two, Fin.prod_univ_three, Fin.sum_univ_three, Finsupp.single_apply,
      h0, h1, h10, h10.symm]

end AbelianGauge
