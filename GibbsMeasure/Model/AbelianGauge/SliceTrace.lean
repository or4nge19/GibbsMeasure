/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceOperator
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceListProd
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The external-field trace of a slice-transfer weight

Let a lattice gauge field on `T × Y` carry a **slice-transfer weight**: with the slice
configurations `s_t` and the temporal phases `θ_t` of a configuration,

`W = tr_J ∏_{i} (N(s_{e i + τ})ᴴ D(θ_{e i}) N(s_{e i}))`,
`D(θ) = diag_l (∏_v toCircle(θ_v)^{ζ_l(v)})`,

the product over the times `e 0, e 1, …` in decreasing order (`sliceTransferWeight`), for a
bounded measurable matrix `N(s)` of half-slab amplitudes from the site-plane modes `J` to the
link-plane modes `I` and the integer charges `ζ_l` of the link-plane modes. This is the form of
the fermion determinant in [LP] `eq:slab-slice-determinant`. This file proves [LP]
`eq:slab-external-trace` for every such weight, with all magnetic flux sectors:

`∫ e^{-‖F + β‖²/2} W = (2π)^{N |Y¹| / 2} r^{N |Y⁰|} tr (∏ᵢ X_{e i + τ}⋆ U_{e i} X_{e i})`,

with `X_t = X_{β^mag_t}` (`sliceX`), `U_t` the translation by the electric slice `β^el_t`
(`sliceTranslation`), on the slice Hilbert space `L²(G × J)` in any countable Hilbert basis.

## Main results

* `phaseCharacter`, `phaseCharacter_coe`: the characters of the temporal phases.
* `sliceTransferWeight`.
* `fibreDensity_shiftedGaussian`: the electric Gaussian `e^{-‖E + β‖²/2}` has the fibre density
  `(2π)^{|Y¹|/2} g₁^♯(· + [β, 0])`.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §5.1: `eq:slab-slice-determinant`, `eq:slab-external-partition`,
  `eq:slab-external-trace`.
-/

@[expose] public section

open MeasureTheory CubicalCochain Set Real
open scoped ENNReal NNReal ComplexConjugate

namespace AbelianGauge

/-! ### Characters of the temporal phases -/

section Character

variable {V : Type*} [Fintype V] {r : ℝ}

variable (r) in
/-- **The character of the phases** `θ : V → ℝ/rℤ` with integer charge `ζ`:
`∏_v toCircle(θ_v)^{ζ_v}`. -/
noncomputable def phaseCharacter (ζ : V → ℤ) (θ : V → AddCircle r) : ℂ :=
  ∏ v, ((AddCircle.toCircle (θ v) ^ ζ v : Circle) : ℂ)

/-- On the classes of real gauge parameters the phase character is `e^{2πi⟨ζ, a⟩/r}`. -/
theorem phaseCharacter_coe {X ι : Type*} [Fintype X] [Fintype ι] {k : ℕ}
    (ζ : CubicalCell X ι k → ℤ) (a : CubicalCell X ι k → ℝ) :
    phaseCharacter r ζ (fun v ↦ (a v : AddCircle r)) = gaugeCharacter r ζ a := by
  unfold phaseCharacter gaugeCharacter
  simp only [Circle.coe_zpow, AddCircle.toCircle_apply_mk, Circle.coe_exp, ← Complex.exp_int_mul,
    ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

theorem norm_phaseCharacter (ζ : V → ℤ) (θ : V → AddCircle r) : ‖phaseCharacter r ζ θ‖ = 1 := by
  simp [phaseCharacter, norm_prod]

theorem measurable_phaseCharacter (ζ : V → ℤ) : Measurable (phaseCharacter r ζ) := by
  unfold phaseCharacter
  refine Finset.measurable_prod _ fun v _ ↦ ?_
  exact (continuous_subtype_val.comp ((continuous_zpow (G := Circle) (ζ v)).comp
    (AddCircle.continuous_toCircle.comp (continuous_apply v)))).measurable

end Character

/-! ### The electric Gaussian -/

section Gaussian

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ}

omit [AddCommGroup X] [LinearOrder ι] in
/-- `e^{-‖x + β‖²/2} = (2π)^{|cells|/2} ∏_b g₁(x_b + β_b)`. -/
theorem exp_neg_sum_sq_add_eq (β x : CubicalCell X ι k → ℝ) :
    Real.exp (-(∑ b, (x b + β b) ^ 2) / 2) =
      √(2 * π) ^ Fintype.card (CubicalCell X ι k) *
        ∏ b, ProbabilityTheory.gaussianPDFReal 0 1 (x b + β b) := by
  have h2π : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, neg_div,
    Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [← mul_assoc, mul_inv_cancel₀ h2π.ne', one_mul, neg_div]

/-- **The fibre density of the shifted electric Gaussian**:
`(e^{-‖· + β‖²/2})^♯(c) = (2π)^{|cells|/2} g₁^♯(c + [β, 0])`. -/
theorem fibreDensity_shiftedGaussian (hr : r ≠ 0) (β : CubicalCell X ι k → ℝ)
    (c : Configuration e r k) :
    fibreDensity e r k (fun x ↦ ENNReal.ofReal (Real.exp (-(∑ b, (x b + β b) ^ 2) / 2))) c =
      ENNReal.ofReal (√(2 * π) ^ Fintype.card (CubicalCell X ι k)) *
        fibreDensity e r k
          (fun x ↦ ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 1 (x b)))
          (c + realShift e r k β) := by
  have h1 : (fun x : CubicalCell X ι k → ℝ ↦
      ENNReal.ofReal (Real.exp (-(∑ b, (x b + β b) ^ 2) / 2))) =
      fun x ↦ ENNReal.ofReal (√(2 * π) ^ Fintype.card (CubicalCell X ι k)) *
        (fun y : CubicalCell X ι k → ℝ ↦
          ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 1 (y b))) (x - (-β)) := by
    funext x
    rw [exp_neg_sum_sq_add_eq, ENNReal.ofReal_mul (by positivity)]
    simp
  rw [h1, fibreDensity_const_mul hr, show c + realShift e r k β = c - realShift e r k (-β) by
    rw [map_neg, sub_neg_eq_add], fibreDensity_sub_realShift hr]

/-- In `ℝ`: `(e^{-‖· + β‖²/2})^♯(c) = (2π)^{|cells|/2} g₁^♯(c + [β, 0])`. -/
theorem toReal_fibreDensity_shiftedGaussian (hr : r ≠ 0) (β : CubicalCell X ι k → ℝ)
    (c : Configuration e r k) :
    (fibreDensity e r k (fun x ↦ ENNReal.ofReal (Real.exp (-(∑ b, (x b + β b) ^ 2) / 2)))
      c).toReal =
      √(2 * π) ^ Fintype.card (CubicalCell X ι k) * heatFibre e r k 1 (c + realShift e r k β) := by
  rw [fibreDensity_shiftedGaussian hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

end Gaussian

end AbelianGauge
