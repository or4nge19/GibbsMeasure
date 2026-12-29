/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.GroupTheory.GroupAction.ConjAct
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.WeightedWilson
public import GibbsMeasure.Model.LatticeGauge.TowerFluctuation

/-!
# The first variation of the weighted Wilson action along gauge orbits and along a line

* `fderiv_weightedWilsonActionC_zero_gaugeDirection`: the first variation at a unitary background
  vanishes on the gauge directions `D(W) ω`;
* `fderiv_weightedWilsonActionC_expUnitary_smul_apply`,
  `hasDerivAt_fderiv_weightedWilsonActionC_expUnitary_smul`: at the background `exp (i s h)` the
  first variation in the direction `h` is the derivative of the action along the line `s h`; at
  `s = 0` it vanishes and its derivative in `s` is `∑_p c(p) τ (curl h (p)²)`.
-/

@[expose] public section

open Complex Filter Topology NormedSpace

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι]
  [LinearOrder ι] (e : ι → X) (τ : A →L[ℂ] ℂ)

/-- The weighted Wilson action at a self-adjoint field `Y` over `W` is its value at the origin over
the twisted background `exp (i Y) W`. -/
theorem weightedWilsonActionC_coe_eq_twistField (c : LatticePlaquette X ι → ℂ)
    (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A) :
    weightedWilsonActionC e τ c W (fun l ↦ (Y l : A)) =
      weightedWilsonActionC e τ c (twistField W Y) 0 := by
  have h : expField (fun l ↦ (Y l : A)) * ((MonoidHom.smulOneHom : unitary A →* A).toHomUnits ∘ W) =
      expField 0 * ((MonoidHom.smulOneHom : unitary A →* A).toHomUnits ∘ twistField W Y) := by
    rw [expField_zero, one_mul, MonoidHom.toHomUnits_smulOneHom_unitary]
    funext l
    ext1
    simp only [Pi.mul_apply, Function.comp_apply, Units.val_mul, coe_expField,
      Unitary.val_toUnits_apply, twistField, Submonoid.coe_mul, selfAdjoint.expUnitary_coe]
  rw [weightedWilsonActionC, weightedWilsonActionC, h]

/-- The weighted Wilson action at the origin is constant on the gauge orbit of the background. -/
theorem weightedWilsonActionC_gaugeTransform_zero (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (c : LatticePlaquette X ι → ℂ) (u : X → unitary A) (W : LatticeLink X ι → unitary A) :
    weightedWilsonActionC e τ c (gaugeTransform LatticeLink.site (LatticeLink.target e) u W) 0 =
      weightedWilsonActionC e τ c W 0 := by
  have hconj : ∀ (g : Aˣ) (x : A), τ ((g : A) * x * ↑g⁻¹) = τ x := fun g x ↦ by
    rw [hτ, ← mul_assoc, Units.inv_mul, one_mul]
  rw [weightedWilsonActionC, weightedWilsonActionC, expField_zero, one_mul, one_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h : (MonoidHom.smulOneHom : unitary A →* A).toHomUnits ∘
      gaugeTransform LatticeLink.site (LatticeLink.target e) u W =
      gaugeTransform LatticeLink.site (LatticeLink.target e)
        ((MonoidHom.smulOneHom : unitary A →* A).toHomUnits ∘ u)
        ((MonoidHom.smulOneHom : unitary A →* A).toHomUnits ∘ W) := by
    funext l
    simp only [Function.comp_apply, gaugeTransform_apply, map_mul, map_inv]
  have hinv : ∀ g H : Aˣ, (g * H * g⁻¹)⁻¹ = g * H⁻¹ * g⁻¹ := fun g H ↦ by group
  rw [h, plaquetteHolonomy_gaugeTransform, hinv, Units.val_mul, Units.val_mul, Units.val_mul,
    Units.val_mul, hconj, hconj]

/-- **The first variation vanishes on the gauge directions**: for a trace `τ`, at every unitary
background `W`, `𝒜′(0) (D(W) ω) = 0`, `D(W) ω = ω(x) - Ad(W(l)) ω(x′)`. -/
theorem fderiv_weightedWilsonActionC_zero_gaugeDirection (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (c : LatticePlaquette X ι → ℂ) (W : LatticeLink X ι → unitary A) (ω : X → selfAdjoint A) :
    fderiv ℂ (weightedWilsonActionC e τ c W) 0 (fun l ↦ (gaugeDirection e W ω l : A)) = 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ fun l ↦ (gaugeCoord e W (t • ω) l : A))
      (fun l ↦ (gaugeDirection e W ω l : A)) 0 := by
    refine hasDerivAt_pi.2 fun l ↦ ?_
    exact ((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (hasDerivAt_pi.1 (hasDerivAt_gaugeCoord e W ω) l)
  have h0 : (fun l ↦ (gaugeCoord e W ((0 : ℝ) • ω) l : A)) = 0 := by
    rw [zero_smul, gaugeCoord_zero]
    rfl
  have h2 := ((analyticAt_weightedWilsonActionC e τ c W
    0).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) h1 h0.symm
  refine h2.unique ((hasDerivAt_const (0 : ℝ)
    (weightedWilsonActionC e τ c W 0)).congr_of_eventuallyEq ?_)
  filter_upwards [eventually_twistField_gaugeCoord e W ω] with t ht
  change weightedWilsonActionC e τ c W (fun l ↦ (gaugeCoord e W (t • ω) l : A)) = _
  rw [weightedWilsonActionC_coe_eq_twistField, ht, weightedWilsonActionC_gaugeTransform_zero e τ hτ]

/-- **The first variation along a line**: at the background `exp (i s h)` the first variation in the
direction `h` is the derivative at `s` of the action of `exp (i t h)`. -/
theorem fderiv_weightedWilsonActionC_expUnitary_smul_apply (c : LatticePlaquette X ι → ℂ)
    (h : LatticeLink X ι → selfAdjoint A) (s : ℝ) :
    fderiv ℂ (weightedWilsonActionC e τ c fun l ↦ selfAdjoint.expUnitary (s • h l)) 0
      (fun l ↦ (h l : A)) = weightedWilsonLineDeriv e τ c (fun l ↦ (h l : A)) s := by
  refine fderiv_apply_eq_of_hasDerivAt_real_line
    (analyticAt_weightedWilsonActionC e τ c _ 0).differentiableAt ?_
  have h1 : (fun t : ℝ ↦ weightedWilsonActionC e τ c (fun l ↦ selfAdjoint.expUnitary (s • h l))
      (0 + t • fun l ↦ (h l : A))) = fun t : ℝ ↦
        weightedWilsonActionC e τ c (1 : LatticeLink X ι → unitary A)
          ((s + t) • fun l ↦ (h l : A)) := by
    funext t
    have h2 : (0 : LatticeLink X ι → A) + t • (fun l ↦ (h l : A)) =
        fun l ↦ (((t • h l : selfAdjoint A)) : A) := by
      rw [zero_add]
      rfl
    have h3 : ((s + t) • fun l ↦ (h l : A)) = fun l ↦ ((((s + t) • h l : selfAdjoint A)) : A) := rfl
    rw [h2, h3, weightedWilsonActionC_coe_eq_twistField e τ c _ (fun l ↦ t • h l),
      weightedWilsonActionC_coe_eq_twistField e τ c _ (fun l ↦ (s + t) • h l)]
    refine congrArg (weightedWilsonActionC e τ c · 0) (funext fun l ↦ ?_)
    rw [twistField, twistField, Pi.one_apply, mul_one, add_comm s t, add_smul]
    exact (Commute.expUnitary_add (a := t • h l) (b := s • h l)
      (((Commute.refl (h l : A)).smul_left t).smul_right s)).symm
  rw [h1]
  have h4 := hasDerivAt_weightedWilsonActionC_smul e τ (Γ := unitary A) c (fun l ↦ (h l : A))
    (s + 0)
  have h5 := HasDerivAt.comp_const_add s (0 : ℝ) h4
  rwa [add_zero] at h5

/-- The derivative of the action along a line vanishes at the origin. -/
theorem weightedWilsonLineDeriv_zero (c : LatticePlaquette X ι → ℂ) (h : LatticeLink X ι → A) :
    weightedWilsonLineDeriv e τ c h 0 = 0 := by
  simp [weightedWilsonLineDeriv, sum_pathGens_invRev_plaquetteWord]

/-- **The first variation along a line at first order**: at the background `exp (i s h)` the first
variation in the direction `h` has the derivative `∑_p c(p) τ (curl h (p)²)` in `s` at `s = 0`. -/
theorem hasDerivAt_fderiv_weightedWilsonActionC_expUnitary_smul
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (c : LatticePlaquette X ι → ℂ)
    (h : LatticeLink X ι → selfAdjoint A) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℂ (weightedWilsonActionC e τ c fun l ↦
        selfAdjoint.expUnitary (s • h l)) 0 (fun l ↦ (h l : A)))
      (∑ p : LatticePlaquette X ι, c p *
        τ (curlC e (fun l ↦ (h l : A)) p * curlC e (fun l ↦ (h l : A)) p)) 0 := by
  simp only [fderiv_weightedWilsonActionC_expUnitary_smul_apply]
  refine (hasDerivAt_weightedWilsonLineDeriv_zero e τ c _).congr_deriv ?_
  exact Finset.sum_congr rfl fun p _ ↦ by rw [wilsonSecond_eq e τ hτ]

end LatticeGauge
