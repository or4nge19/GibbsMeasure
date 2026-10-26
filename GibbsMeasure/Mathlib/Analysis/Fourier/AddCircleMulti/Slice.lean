/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.StripShift
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircle.Coeff

/-!
# Bounds on torus Fourier coefficients from coordinate slices

Fubini expresses a torus coefficient as the average of one-dimensional coefficients against
a character of norm one. A uniform slice bound therefore also bounds the full coefficient.
-/

@[expose] public section

open Complex Real MeasureTheory

namespace UnitAddTorus

/-- A uniform bound on coordinate-slice Fourier coefficients bounds the torus coefficient. -/
theorem norm_mFourierCoeff_le_of_fourierCoeffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {n : ℕ} {f : UnitAddTorus (Fin (n + 1)) → E}
    (hf : Continuous f) (ν : Fin (n + 1)) (m : Fin (n + 1) → ℤ) {C : ℝ}
    (hC : ∀ y : Fin n → UnitAddCircle,
      ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
        (fun x : ℝ ↦ f (Fin.insertNth ν (x : UnitAddCircle) y)) (m ν)‖ ≤ C) :
    ‖mFourierCoeff f m‖ ≤ C := by
  rw [mFourierCoeff_eq_integral_insertNth hf ν]
  have hb : ∀ y : Fin n → UnitAddCircle,
      ‖mFourier (-(m ∘ ν.succAbove)) y • (∫ x : ℝ in (0 : ℝ)..1,
        cexp (-2 * π * I * (m ν) * x) • f (Fin.insertNth ν (x : UnitAddCircle) y))‖ ≤ C := by
    intro y
    rw [norm_smul, norm_mFourier_apply, one_mul]
    convert hC y using 1
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, one_smul, fourier_coe_apply, ofReal_one, div_one,
      Int.cast_neg]
    congr 2
    funext x
    congr 2
    ring
  simpa using norm_integral_le_of_norm_le_const
    (μ := Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) (Filter.Eventually.of_forall hb)

end UnitAddTorus
