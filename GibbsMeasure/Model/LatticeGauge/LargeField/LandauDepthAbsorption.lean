/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRetained
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauAPrioriRows
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRows
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryTrace

/-!
# Absorption for the normalised Landau representative

The gauge equation recovers the determinant of each link exponential.
The small logarithm thus belongs to the traceless colour space. The
retained datum and the curl estimate close the weighted row inequality.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n]

local notation "𝔄" => Matrix n n ℂ
local notation "SU" => Matrix.specialUnitaryGroup n ℂ
local notation "E" => EuclideanSpace ℂ κ

omit [Fintype ι] [LinearOrder ι] in
/-- The determinant of the gauge equation forces a small link logarithm to
be traceless. This uses only the equation on the given link. -/
theorem mem_tracelessSelfAdjoint_of_gaugeTransform_twistField [DecidableEq n]
    {X : Type*} [AddCommGroup X] (e : ι → X) (U V : LatticeLink X ι → SU) (v : X → SU)
    (Y : LatticeLink X ι → selfAdjoint 𝔄) (l : LatticeLink X ι)
    (heq : Matrix.specialUnitaryGroup.toUnitary (V l) =
      gaugeTransform LatticeLink.site (LatticeLink.target e)
        (Matrix.specialUnitaryGroup.toUnitary ∘ v)
        (twistField (Matrix.specialUnitaryGroup.toUnitary ∘ U) Y) l)
    (hs : Fintype.card n * ‖(Y l : 𝔄)‖ < 2 * Real.pi) :
    (Y l : 𝔄) ∈ tracelessSelfAdjoint n := by
  let f := Matrix.specialUnitaryGroup.toUnitary (n := n)
  let z := (v l.site)⁻¹ * V l * v (l.target e) * (U l)⁻¹
  have hz : f z = selfAdjoint.expUnitary (Y l) := by
    change f (V l) = f (v l.site) * (selfAdjoint.expUnitary (Y l) * f (U l)) *
      (f (v (l.target e)))⁻¹ at heq
    unfold z
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, heq]
    group
  refine ⟨(Y l).2, Matrix.trace_eq_zero_of_exp_mem_specialUnitaryGroup ?_ hs⟩
  change ((selfAdjoint.expUnitary (Y l) : unitary 𝔄) : 𝔄) ∈ SU
  rw [← hz]
  exact z.2

variable [Nonempty ι] [DecidableEq n] [Nonempty n] [Fintype κ] [DecidableEq κ]
  {L : ℕ} [NeZero L]

/-- Absorbed jet estimate from regularity, the mixed discrepancy, the normaliser
and the projected equation. All thresholds are independent of depth and volume. -/
theorem exists_norm_le_of_landau_mixedData
    {𝔤 : Submodule ℝ 𝔄} (b : Module.Basis κ ℝ 𝔤) (p : κ → 𝔄 →L[ℂ] ℂ)
    (hp : ∀ i j, p i (b j : 𝔄) = if i = j then 1 else 0)
    (σ : unitary 𝔄 →* unitary (E →L[ℂ] E)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : E →L[ℂ] E) - 1‖ ≤ Cσ * ‖(u : 𝔄) - 1‖)
    (hg : ∀ u, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ 𝔄 u))
    (hU : ∀ u i j, (σ u : E →L[ℂ] E) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u (b j : 𝔄)))
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let d := (Fintype.card ι : ℝ)
    ∃ B₀ ≥ 1, ∃ C₂ ≥ 0, ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ δ > 0, ∃ τ > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (U V : LevelField ι n L N K) (v : X → unitary 𝔄)
      (Y : FineField ι 𝔄 L N K) (α β S : ℝ), 0 ≤ α → α ≤ ε → 0 ≤ β → β ≤ δ → 0 ≤ S → S ≤ τ →
    let W := toUnitaryLevelField U
    let reg := domainRegularSet (Pi.single · 1) (plaquetteDivergence (A := 𝔄)
      (Pi.single · 1) 1) L (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z σ)
    let w := fun l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l
    W ∈ reg → toUnitaryLevelField V ∈ reg →
    (∀ (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)),
      ‖(mixedData Ω V i l : 𝔄) - mixedData Ω U i l‖ < β) →
    toUnitaryLevelField V = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) v (twistField W Y) →
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      v (towerLift L N K i z) * towerNewNormalizer contourFamily W (twistField W Y) i z = 1) →
    multiscaleLandauProjection univ L K Ω (fun l ↦ σ (W l)) Q a *ᵥ (fun z ↦ p z.1.2
      (backgroundDivergence (Pi.single · 1) W Y z.1.1)) = 0 →
    (∀ l, (Y l : 𝔄) ∈ 𝔤) → (∀ l, w l * ‖(Y l : 𝔄)‖ ≤ S) →
    36 * (d * L ^ 3) * B₀ * S ≤ 1 / 2 → 50 * (d * L ^ 3) * S ≤ 1 →
    ‖ScaledSup.ofFun (covariantGradScaling (Pi.single · 1) W w
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun r ↦ w r.1 ^ 2)
      (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : 𝔄))‖ ≤
      B₀ * (4 * α + 2 * (2 * d * L * β) + 2 * (1 + C₂) * S ^ 2 +
        20 * (d * L ^ 3) * α * S) := by
  intro d
  obtain ⟨B₀, hB₀, ν, r, ε, hε, H⟩ :=
    exists_norm_le_of_retained_and_curlAdjointCurl (ι := ι) b p hp σ hCσ hσ hg hU hL ha
  obtain ⟨ν', r', ε', hε', δ, hδ, τ, hτ, C₂, hC₂, HQ⟩ :=
    exists_norm_towerBlockSumAverage_le_of_mixedData (ι := ι) (n := n) (show 2 ≤ L by omega)
  refine ⟨B₀, hB₀, C₂, hC₂, max ν ν', max (max r r') (4 * L), min ε ε', lt_min hε hε',
    δ, hδ, τ, hτ, ?_⟩
  intro N K M _ ϱ Ω hN hr hΩ h0 X U V v Y α β S hα hαε hβ hβδ hS hSτ W reg Q w
    hW hV hd heq hn hE hY hw h36 h50
  have htw : twistField W Y ∈ reg := by
    rw [heq] at hV
    exact (gaugeTransform_mem_domainRegularSet_iff (Pi.single · 1)
      (norm_plaquetteDivergence_gaugeTransform (Pi.single · 1) 1) v _).mp hV
  have hdiv (x) : backgroundDivergence (Pi.single · 1) W Y x ∈ 𝔤 := by
    rw [backgroundDivergence_apply]
    exact 𝔤.sum_mem fun μ _ ↦ 𝔤.sub_mem
      (hg (W ⟨x - Pi.single μ 1, μ⟩)⁻¹ (hY ⟨x - Pi.single μ 1, μ⟩)) (hY _)
  have hscale (l) : layerScale L K Ω l.site ≤ w l :=
    layerScale_le_pow_linkLayer (NeZero.pos L) _ _ l
  have hval (l) := (mul_le_mul_of_nonneg_right (hscale l) (norm_nonneg _)).trans (hw l)
  have hdata := HQ (le_of_max_le_right hN) (le_of_max_le_right (le_of_max_le_left hr))
    hΩ h0 U V v Y α β S hα (hαε.trans (min_le_right _ _)) hβ hβδ hS hSτ
    (plaquetteDivergence (Pi.single · 1) 1) (fun _ ↦ α) hW hV hd heq hn hval
  let J := ‖ScaledSup.ofFun (covariantGradScaling (Pi.single · 1) W w
    (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun r ↦ w r.1 ^ 2)
    (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : 𝔄))‖
  have hJ : 0 ≤ J := norm_nonneg _
  have hc := norm_curlAdjointCurl_le_of_norm_ofFun_covariantGradScaling_le
    (NeZero.pos L) hΩ.isMultiscaleGeometry.nested hΩ.separated_of_one_le (le_of_max_le_right hr)
    W Y (w := w) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
    (w' := fun r ↦ w r.1 ^ 2) (fun _ ↦ sq_nonneg _)
    (fun r ↦ pow_le_pow_left₀ (layerScale_pos (NeZero.pos L) _).le (hscale r.1) _)
    hα hS hJ hW htw hval le_rfl
  have h := H (le_of_max_le_left hN) (le_of_max_le_left (le_of_max_le_left hr)) hΩ h0
    W Y α (2 * d * L * β + C₂ * S ^ 2)
    (2 * α + d * L ^ 3 * (36 * S * J + 50 * S ^ 3 + 10 * S * α)) hα
    (hαε.trans (min_le_left _ _)) (by unfold d; positivity) (by unfold d; positivity)
    hW hdiv hE (fun i l ↦ (hdata i l).le) hc
  exact le_of_le_mul_add_curlBound h hJ (zero_le_one.trans hB₀) le_rfl h36 h50

end LatticeGauge.LargeField
