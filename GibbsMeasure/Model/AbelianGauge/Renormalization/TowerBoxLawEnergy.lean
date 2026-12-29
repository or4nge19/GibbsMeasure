/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Integral.QuadraticEvent
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerBoxLaw
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerSumRuleWeighted

/-! # The chamber energy on an event under the blocked determinant law -/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Matrix LatticeGauge LatticeGauge.Abelian
  CubicalCell AffineSignedPerm EuclideanSpace ExteriorAlgebra
open scoped ComplexOrder

namespace AbelianGauge

/-- Positive mass and integrable observables transfer from the weighted box integral to
its normalized tower law. Absolute continuity transports all pointwise energy identities. -/
theorem towerBoxLaw_of_pos_integral {ι : Type*} [Fintype ι] [LinearOrder ι]
    (L : ℕ) [NeZero L] {κ : Type*} [Fintype κ] (k N : ℕ) [NeZero N] (qb : Fin k → ℝ)
    (w : (TowerBasisIndex ι L κ N k → ℝ) → ℝ) (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z)
    (hwI : IntegrableOn w (towerBox ι L (κ := κ) k N qb) (Measure.pi fun _ ↦ gaussianReal 0 1))
    (hI : 0 < ∫ z in towerBox ι L (κ := κ) k N qb, w z ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) :
    let s := towerBox ι L (κ := κ) k N qb
    let ν := Measure.pi fun _ : TowerBasisIndex ι L κ N k ↦ gaussianReal 0 1
    let P := towerBoxLaw ι L k N qb w
    IsProbabilityMeasure P ∧ P ≪ ν.restrict s ∧
    ∀ f : (TowerBasisIndex ι L κ N k → ℝ) → ℝ, Integrable f P ↔
      IntegrableOn (fun z ↦ w z * f z) s ν := by
  intro s ν P
  have hs : MeasurableSet s := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet
  let W := towerWeightedGaussian ι L k N w
  have hmass : W s = ENNReal.ofReal (∫ z in s, w z ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hwI (ae_of_all _ hw0)]
    exact MeasureTheory.withDensity_apply _ hs
  have h0 : W s ≠ 0 := by rw [hmass]; exact (ENNReal.ofReal_pos.2 hI).ne'
  have ht : W s ≠ ⊤ := by rw [hmass]; exact ENNReal.ofReal_ne_top
  have hP : P = (W s)⁻¹ • (ν.restrict s).withDensity (fun z ↦ ENNReal.ofReal (w z)) := by
    change (W s)⁻¹ • (ν.withDensity _).restrict s = _
    rw [restrict_withDensity hs]
  refine ⟨isProbabilityMeasure_towerBoxLaw k N qb w h0 ht, ?_, fun f ↦ ?_⟩
  · rw [hP]
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous ..)
  · rw [hP, integrable_inv_smul_measure h0 ht,
      integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal (ae_of_all _ fun _ ↦
        ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul, IntegrableOn]

end AbelianGauge

/-- info: 'AbelianGauge.towerBoxLaw_of_pos_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerBoxLaw_of_pos_integral
