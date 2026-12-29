/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalPullback
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthInstance
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthReturn

/-!
# A critical configuration is critical in the chart

* `LargeField.exists_isCriticalConfiguration_twistField_of_normaliser`: T. Bałaban, CMP 102 (1985),
  277, Proposition 2, p. 281, in the direction from the class to the logarithm.
-/

@[expose] public section

open Finset Filter Topology Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n : Type*} [Fintype ι] [LinearOrder ι]
  [Fintype n] [DecidableEq n] [Nonempty n] {L : ℕ} [NeZero L]

local notation "A" => Matrix n n ℂ
local notation "SU" => Matrix.specialUnitaryGroup n ℂ

/-- **A critical configuration of the class is critical in the chart**, `SU(n)`, `L ≥ 2` (T.
Bałaban, CMP 102 (1985), 277, Proposition 2, p. 281). Let `W` and `U'` be in the class (2) of
threshold `α`, `U'` critical there with its averages, and `U' = v · exp(i y) W` with `y` traceless
and `v` at the normaliser condition. Then `y` is critical for the action of `exp(i z) W` among the
traceless fields `z` with the logarithmic averages of `y`. AGAINST THE PRINT: `Ω₀` is the torus, and
no gauge condition is put on `y` or `z`; the print has the Landau gauge (21). -/
theorem exists_isCriticalConfiguration_twistField_of_normaliser (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ τ > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    let H : (LatticeLink X ι → unitary A) → LatticeLink X ι → A :=
      plaquetteDivergence (Pi.single · 1) 1
    ∀ α : ℝ, 0 ≤ α → α ≤ ε →
    let reg := domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ
    ∀ (U U' : LevelField ι n L N K) (y : FineField ι A L N K) (v : X → SU)
      (Φ : MixedField ι n L N K Ω),
    let W := toUnitaryLevelField U
    let data := fun (z : FineField ι A L N K) (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord contourFamily W i z b.1
    W ∈ reg → (∀ l, (y l : A) ∈ tracelessSelfAdjoint n) →
    (∀ l, (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l * ‖(y l : A)‖ < τ) →
    toUnitaryLevelField U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Matrix.specialUnitaryGroup.toUnitary ∘ v) (twistField W y) →
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
        towerNewNormalizer contourFamily W (twistField W y) i z = 1) →
    IsCriticalConfiguration (fun (V : LevelField ι n L N K) l ↦ (V l : A))
      (domainWilsonAction Set.univ) (mixedData Ω) (reg.preimage toUnitaryLevelField) Φ U' →
    IsCriticalConfiguration id
      (fun z ↦ plaquetteAction (Pi.single · 1) (reTrace n) univ (twistField W z)) data
      {z | ∀ l, (z l : A) ∈ tracelessSelfAdjoint n} (data y) y := by
  obtain ⟨ν, ϱ₀, ε, hε, τ, hτ, ret⟩ := exists_return_of_regular (ι := ι) (n := n) hL
  refine ⟨ν, max ϱ₀ (2 * Fintype.card ι * L), ε, hε, τ, hτ, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hroot X H α hα hsmall reg U U' y v Φ W data hW hyC hyτ heq hn hcrit
  obtain ⟨w, V, hV, hdata⟩ := ret hN (le_of_max_le_left hϱ) hg hroot α hα hsmall (fun _ ↦ α) U hW
  obtain ⟨B, hB⟩ : ∃ B : Set (FineField ι A L N K), B = {y : FineField ι A L N K |
      (∀ l, (y l : A) ∈ tracelessSelfAdjoint n) ∧
      ∀ l, (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l * ‖(y l : A)‖ ≤ τ} := ⟨_, rfl⟩
  rw [← hB] at hV hdata
  have hyB : y ∈ B := hB ▸ ⟨hyC, fun l ↦ (hyτ l).le⟩
  obtain ⟨hVy, hny, -, -, hdiff⟩ := hV y hyB
  have hty : twistField W y ∈ reg := by
    have h : toUnitaryLevelField U' ∈ reg := hcrit.1
    rw [heq] at h
    exact (gaugeTransform_mem_domainRegularSet_iff (Pi.single · 1)
      (norm_plaquetteDivergence_gaugeTransform (Pi.single · 1) 1) _ _).mp h
  have hcrit' := (isCriticalConfiguration_iff_of_normaliser (Ω₀ := Set.univ) (Φ := Φ) (Ωr := Ω)
    (m := K) (Y := Set.univ) (ε := fun _ ↦ α) (εl := fun _ ↦ α) hg hroot (le_of_max_le_right hϱ)
    (towerNewNormalizer contourFamily W (twistField W y)) (twistField W y) v (w y) U' (V y)
    heq hVy hn hny).mp hcrit
  have hopen : ∀ᶠ z in 𝓝 y, twistField W z ∈ reg := by
    have hc : ContinuousAt (fun z ↦ twistField W z) y := continuousAt_pi.mpr fun l ↦
      IsInducing.subtypeVal.continuousAt_iff.mpr (analyticAt_coe_twistField W l y).continuousAt
    exact hc.eventually ((isOpen_domainRegularSet (Pi.single · 1)
      (continuous_plaquetteDivergence (Pi.single · 1) 1) L (fun _ ↦ α) (fun _ ↦ α) Ω K
        Set.univ).mem_nhds hty)
  have hBn : B ∈ 𝓝[{z | z ∈ {z : FineField ι A L N K | ∀ l, (z l : A) ∈ tracelessSelfAdjoint n} ∧
      data z = data y}] y := by
    have hlt : ∀ᶠ z : FineField ι A L N K in 𝓝 y,
        ∀ l, (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l * ‖(z l : A)‖ < τ :=
      eventually_all.mpr fun l ↦ (Continuous.tendsto (by fun_prop) y).eventually
        (gt_mem_nhds (hyτ l))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hlt] with z hz hzτ
    exact hB ▸ ⟨hz.1, fun l ↦ (hzτ l).le⟩
  have key : IsCriticalConfiguration id
      (fun z ↦ (Fintype.card n : ℝ)⁻¹ *
        plaquetteAction (Pi.single · 1) (reTrace n) univ (twistField W z)) data
      {z | ∀ l, (z l : A) ∈ tracelessSelfAdjoint n} (data y) y := by
    refine hcrit'.of_eventually_comp_coordinates (r := V) hyC rfl rfl
      (hdiff.mono_of_mem_nhdsWithin hBn) ?_
    filter_upwards [hBn, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hopen] with z hz hzd hzr
    obtain ⟨-, -, hact, hreg, -⟩ := hV z hz
    exact ⟨hreg.mpr hzr, (hdata z hz y hyB hzr hty fun i b ↦
      congrFun (congrFun hzd.2 i) b).trans hcrit'.2.1, hact⟩
  exact key.of_comp (F := id) hyC rfl (c := (Fintype.card n : ℝ)⁻¹) (by positivity) (fun _ ↦ rfl)
    (fun _ h h' ↦ ⟨h, h'⟩) fun _ h ↦ h

end LatticeGauge.LargeField
