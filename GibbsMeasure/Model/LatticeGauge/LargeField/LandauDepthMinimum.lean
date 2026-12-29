/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMapTangent
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthStationarity

/-!
# First variation at the background of the Wilson chart

A direction in the real kernel need not stay on the nonlinear fibre along
a straight line. The linearising change bends the line into the fibre while
preserving its tangent and the chosen real subspace. This gives the vanishing
first variation used by the lower bound on the action.
-/

@[expose] public section

open Finset Filter Topology Complex

namespace LatticeGauge

variable {X ι A E G B : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι]
  [CStarAlgebra A] [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup G]
  [NormedSpace ℂ G] [CompleteSpace G]

local notation "Y" => LatticeLink X ι → selfAdjoint A
local notation "Z" => LatticeLink X ι → A

/-- At the origin, the uncorrected Wilson derivative vanishes on the real kernel
of the constraint. It suffices that the lifted remainder preserve the real
subspace and that the zero set there give the physical data locally. -/
theorem IsCriticalConfiguration.fderiv_weightedWilsonActionC_zero_of_linearizingMap
    (e : ι → X) (W : LatticeLink X ι → unitary A) (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a, τ (star a) = star (τ a)) {Q : Y → B} {C : Set Y}
    (hc : IsCriticalConfiguration id (fun v ↦ plaquetteAction e
      (reCLM ∘L τ.restrictScalars ℝ) univ (twistField W v)) Q C (Q 0) 0)
    (T : E →L[ℂ] Z) {F : E → G} (hF : AnalyticAt ℂ F 0) (h₀ : F 0 = 0)
    (H : G →L[ℂ] E) (hH : ∀ w, fderiv ℂ F 0 (H w) = w)
    (S : Submodule ℝ E) (hS : IsClosed (S : Set E))
    (hmem : ∀ᶠ z in 𝓝 0, z ∈ S → H (F z - fderiv ℂ F 0 z) ∈ S)
    (hdata : ∀ᶠ z in 𝓝 0, z ∈ S → F z = 0 →
      ∃ y ∈ C, Q y = Q 0 ∧ T z = fun a ↦ (y a : A))
    (d : E) (hd : d ∈ S) (hQ : fderiv ℂ F 0 d = 0) :
    fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) W) 0 (T d) = 0 := by
  let χ := fun z ↦ z - H (linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) H z)
  obtain ⟨hχ₀, hχ, he⟩ :=
    hF.hasStrictFDerivAt.hasFDerivAt_sub_linearizingMap_zero h₀ H hH
  have hC : HasStrictFDerivAt (fun z ↦ F z - fderiv ℂ F 0 z) (0 : E →L[ℂ] G) 0 :=
    (hF.hasStrictFDerivAt.sub (fderiv ℂ F 0).hasStrictFDerivAt).congr_fderiv (sub_self _)
  have hm := hC.eventually_sub_linearizingMap_mem (by simp [h₀]) H S
    (hS.preimage H.continuous) hmem
  have hT : HasFDerivAt (fun z ↦ T (χ z)) T 0 := by
    refine HasFDerivAt.comp (𝕜 := ℂ) (g := ⇑T) (g' := T) (f := χ) (f' := 1) 0 ?_ hχ
    exact T.hasFDerivAt
  have hz : T (χ 0) = 0 := (congrArg T hχ₀).trans (map_zero T)
  have hc' := hc.fderiv_wilsonActionC_comp_eq_zero e W τ hτ (fun z ↦ T (χ z))
    hT.differentiableAt hz d
  let g := fun t : ℝ ↦ (0 : E) + (t : ℂ) • d
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by
    have h : Continuous g := continuous_const.add (continuous_ofReal.smul continuous_const)
    simpa [g] using h.tendsto 0
  have ht' : Tendsto (fun t ↦ χ (g t)) (𝓝 0) (𝓝 0) := by
    have h : Tendsto χ (𝓝 0) (𝓝 (χ 0)) := hχ.continuousAt
    rw [show χ 0 = 0 from hχ₀] at h
    exact h.comp ht
  have hline : ∀ᶠ t : ℝ in 𝓝 0, ∃ y ∈ C, Q y = Q 0 ∧ T (χ (g t)) = fun a ↦ (y a : A) := by
    filter_upwards [ht.eventually he, ht.eventually hm, ht'.eventually hdata] with t he' hm' hy
    apply hy
    · apply hm'
      simpa only [g, zero_add, Complex.coe_smul] using S.smul_mem t hd
    · exact he'.trans (by simp [g, hQ])
  have hact : HasFDerivAt (weightedWilsonActionC e τ (fun _ ↦ 1) W)
      (fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) W) 0) (T (χ 0)) := by
    rw [hz]
    exact (analyticAt_weightedWilsonActionC e τ (fun _ ↦ 1) W 0).differentiableAt.hasFDerivAt
  have h := hc' hline
  change fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) W ∘ fun z ↦ T (χ z)) 0 d = 0 at h
  rw [(hact.comp 0 hT).fderiv] at h
  exact h

end LatticeGauge
