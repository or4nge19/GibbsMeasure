/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Fourier coefficients on the torus: linearity

For integrable functions on `UnitAddTorus d = (ℝ/ℤ)^d`:

* `UnitAddTorus.mFourierCoeff_add`, `UnitAddTorus.mFourierCoeff_sub`,
  `UnitAddTorus.mFourierCoeff_neg`: the coefficients are additive;
* `UnitAddTorus.mFourierCoeff_comp_continuousLinearMap`: `(L ∘ f)^(n) = L (f̂(n))`.

Modulation (`UnitAddTorus.mFourierCoeff_mFourier_smul`) and the continuous difference
(`UnitAddTorus.mFourierCoeff_sub_of_continuous`) are in
`GibbsMeasure/Mathlib/Analysis/Fourier/AddCircleMultiSeries`.

Searched (pin `d13f23b7`): `Mathlib/Analysis/Fourier/AddCircleMulti.lean` (`mFourierCoeff` and
`mFourierCoeffOn` only for `L²` functions through `mFourierBasis`); the one-variable
`fourierCoeff_add`-type lemmas have no torus analogue.
-/

@[expose] public section

noncomputable section

open MeasureTheory

/-- As in `Mathlib/Analysis/Fourier/AddCircleMulti.lean`, the measure on `ℝ / ℤ` is the Haar
probability measure, so that `volume` on `UnitAddTorus d` is the one used by `mFourierCoeff`. -/
local instance measureSpaceUnitAddCircleCoeff : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

namespace UnitAddTorus

variable {d : Type*} [Fintype d] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem integrable_mFourier_smul {f : UnitAddTorus d → E} (hf : Integrable f) (n : d → ℤ) :
    Integrable fun x ↦ mFourier n x • f x :=
  hf.bdd_smul 1 (mFourier n).continuous.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simp [mFourier, fourier_apply, norm_prod, Circle.norm_coe])

theorem mFourierCoeff_add {f g : UnitAddTorus d → E} (hf : Integrable f) (hg : Integrable g)
    (n : d → ℤ) : mFourierCoeff (f + g) n = mFourierCoeff f n + mFourierCoeff g n := by
  simp only [mFourierCoeff, Pi.add_apply, smul_add]
  exact integral_add (integrable_mFourier_smul hf _) (integrable_mFourier_smul hg _)

theorem mFourierCoeff_sub {f g : UnitAddTorus d → E} (hf : Integrable f) (hg : Integrable g)
    (n : d → ℤ) : mFourierCoeff (f - g) n = mFourierCoeff f n - mFourierCoeff g n := by
  simp only [mFourierCoeff, Pi.sub_apply, smul_sub]
  exact integral_sub (integrable_mFourier_smul hf _) (integrable_mFourier_smul hg _)

theorem mFourierCoeff_neg (f : UnitAddTorus d → E) (n : d → ℤ) :
    mFourierCoeff (-f) n = -mFourierCoeff f n := by
  simp only [mFourierCoeff, Pi.neg_apply, smul_neg, integral_neg]

/-- **Fourier coefficients commute with continuous linear maps**: `(L ∘ f)^(n) = L (f̂(n))`. -/
theorem mFourierCoeff_comp_continuousLinearMap [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : UnitAddTorus d → E} (hf : Integrable f) (n : d → ℤ) :
    mFourierCoeff (fun x ↦ L (f x)) n = L (mFourierCoeff f n) := by
  simp only [mFourierCoeff, ← L.map_smul]
  exact L.integral_comp_comm (integrable_mFourier_smul hf _)

end UnitAddTorus
