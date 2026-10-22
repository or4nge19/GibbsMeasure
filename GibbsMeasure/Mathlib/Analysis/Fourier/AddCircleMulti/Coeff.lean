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
  `UnitAddTorus.mFourierCoeff_neg`, `UnitAddTorus.mFourierCoeff_finset_sum`,
  `UnitAddTorus.mFourierCoeff_const_smul`: the coefficients are linear;
* `UnitAddTorus.mFourierCoeff_comp_continuousLinearMap`: `(L ∘ f)^(n) = L (f̂(n))`;
* `UnitAddTorus.mFourier_piSingle`: `e_{σ e_μ}(x) = e^{2πi σ x_μ}`;
* `UnitAddTorus.volume_singleton`: points are null for the Haar measure.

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

theorem mFourierCoeff_finset_sum {ι : Type*} (t : Finset ι) {f : ι → UnitAddTorus d → E}
    (hf : ∀ i ∈ t, Integrable (f i)) (n : d → ℤ) :
    mFourierCoeff (fun x ↦ ∑ i ∈ t, f i x) n = ∑ i ∈ t, mFourierCoeff (f i) n := by
  simp only [mFourierCoeff, Finset.smul_sum]
  exact integral_finsetSum _ fun i hi ↦ integrable_mFourier_smul (hf i hi) _

theorem mFourierCoeff_const_smul (c : ℂ) (f : UnitAddTorus d → E) (n : d → ℤ) :
    mFourierCoeff (fun x ↦ c • f x) n = c • mFourierCoeff f n := by
  simp only [mFourierCoeff, smul_comm (mFourier (-n) _) c]
  exact integral_smul c _

/-- **Fourier coefficients commute with continuous linear maps**: `(L ∘ f)^(n) = L (f̂(n))`. -/
theorem mFourierCoeff_comp_continuousLinearMap [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : UnitAddTorus d → E} (hf : Integrable f) (n : d → ℤ) :
    mFourierCoeff (fun x ↦ L (f x)) n = L (mFourierCoeff f n) := by
  simp only [mFourierCoeff, ← L.map_smul]
  exact L.integral_comp_comm (integrable_mFourier_smul hf _)

/-- The character of `σ e_μ` reads the `μ`-th coordinate: `e_{σ e_μ}(x) = e^{2πi σ x_μ}`. -/
theorem mFourier_piSingle [DecidableEq d] (μ : d) (σ : ℤ) (x : UnitAddTorus d) :
    mFourier (Pi.single μ σ) x = fourier σ (x μ) := by
  simp only [mFourier, ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single μ (fun ν _ hν ↦ by simp [Pi.single_eq_of_ne hν]) (by simp),
    Pi.single_eq_same]

/-- **Points are null on the torus**: the Haar measure of `(ℝ/ℤ)^d`, `d` nonempty, has no atoms
(each factor gives a closed ball of radius `0` the measure `min 1 0 = 0`). -/
theorem volume_singleton [Nonempty d] (x : UnitAddTorus d) :
    volume ({x} : Set (UnitAddTorus d)) = 0 := by
  have : NullSingletonClass (volume : Measure UnitAddCircle) := ⟨fun y ↦ by
    have h := AddCircle.volume_closedBall (T := 1) (x := y) 0
    rw [Metric.closedBall_zero, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one,
      one_smul, mul_zero, min_eq_right zero_le_one, ENNReal.ofReal_zero] at h
    exact h⟩
  have : SigmaFinite (volume : Measure UnitAddCircle) :=
    inferInstanceAs (SigmaFinite AddCircle.haarAddCircle)
  exact measure_singleton x

end UnitAddTorus
