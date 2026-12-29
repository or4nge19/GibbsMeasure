/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeDepth
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthPlaquette

/-!
# The plaquette depth induction for small mixed data

Fix the branch radius and the contraction constant first. The incoming jet,
the displacement and the ball radius all shrink linearly with the data.
One threshold thus suffices for the normaliser at every intermediate depth.
-/

@[expose] public section

open Finset Matrix Metric Complex NormedSpace ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [Fintype n] [DecidableEq n] [Nonempty n] [Fintype κ] [DecidableEq κ]
  {L : ℕ} [NeZero L]

local notation "𝔄" => Matrix n n ℂ
local notation "SU" => Matrix.specialUnitaryGroup n ℂ
local notation "𝔼" => EuclideanSpace ℂ κ

/-- Regular fields with close mixed data admit a normalised representative
with zero projected divergence and a depth-independent jet estimate. -/
theorem exists_landauGauge_of_regular_plaquette {𝔤 : Submodule ℝ 𝔄}
    (b : Module.Basis κ ℝ 𝔤) (htr : 𝔤 ≤ tracelessSelfAdjoint n)
    (hge : tracelessSelfAdjoint n ≤ 𝔤)
    (p : κ → 𝔄 →L[ℂ] ℂ) (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : 𝔄) = if i = j then 1 else 0)
    (σ : unitary 𝔄 →* unitary (𝔼 →L[ℂ] 𝔼)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cσ * ‖(u : 𝔄) - 1‖)
    (hU : ∀ u i j, (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u (b j : 𝔄)))
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let d := (Fintype.card ι : ℝ)
    let c := 2 + ((L + Fintype.card ι * L : ℕ) : ℝ) + 512 * (d + 1) ^ 3 *
      (L : ℝ) ^ 3 / (1 - ((L : ℝ) ^ 2)⁻¹)
    ∃ B₀ ≥ 1, ∃ γ > 0, ∃ ϱ₀ : ℝ, ∃ ν : ℕ,
    ∀ (N K M : ℕ) [NeZero N] (ϱ : ℝ), ν ≤ N → ϱ₀ ≤ ϱ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (Ω : ℕ → Finset X) (k : ℕ), IsDomainSequence L N K M ϱ Ω → Ω 0 = univ → k ≤ K →
    let H := plaquetteDivergence (A := 𝔄) (fun μ ↦ (Pi.single μ 1 : X)) 1
    ∀ (α e : ℝ), 0 ≤ α → 0 ≤ e → 0 < α + e → α + e ≤ γ →
    let β := c * (α + e)
    let t := 5 * d * L * (2 * B₀) * (α + β)
    let Δ := truncatedDomains Ω
    let reg := fun j ↦ domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) (fun _ ↦ α)
      (Δ j) K Set.univ
    ∀ (U V : LevelField ι n L N K) (W : LatticeLink X ι → unitary 𝔄), toUnitaryLevelField U = W →
    W ∈ reg k → toUnitaryLevelField V ∈ reg k →
    (∀ (i : Fin (K + 1)) (l : ↥(retainedBonds L N K (Δ k) i)),
      ‖(mixedData (Δ k) V i l : 𝔄) - mixedData (Δ k) U i l‖ ≤ e) →
    let w := fun j l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K (Δ j) l
    let jet := fun j (Y : FineField ι 𝔄 L N K) ↦ ‖ofFun (covariantGradScaling
      (Pi.single · 1) W (w j) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun z ↦ w j z.1 ^ 2) (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : 𝔄))‖
    let T := fun l ↦ σ (W l)
    let Q := fun j ↦ cellKernelMatrix L K (Δ j)
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K (Δ j) W c z σ)
    let R := fun j ↦ multiscaleLandauProjection univ L K (Δ j) T (Q j) a
    let E := fun j Y ↦ R j *ᵥ (fun z ↦ p z.1.2
      (backgroundDivergence (Pi.single · 1) W Y z.1.1)) = 0
    let eqn := fun (V' : LevelField ι n L N K) (v : X → SU) Y ↦
      toUnitaryLevelField V' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Matrix.specialUnitaryGroup.toUnitary ∘ v) (twistField W Y)
    let nc := fun j (v : X → SU) Y ↦ ∀ i ≤ K, ∀ z ∈ levelSites L N K (Δ j) i,
      Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
        towerNewNormalizer contourFamily W (twistField W Y) i z = 1
    ∃ v Y, eqn V v Y ∧ nc k v Y ∧ E k Y ∧ jet k Y ≤ t := by
  intro d c
  obtain ⟨B₀, hB₀, η, hη, δ, hδ, γ, hγ, q, hq, ϱ₁, ν₁, step⟩ :=
    exists_gaugeTransform_twistField_of_regular_plaquette (ι := ι) b htr hge p hp hpb σ
      hCσ hσ hU hL ha
  obtain ⟨ν₂, ϱ₂, ε, hε, τ, hτ, δ₀, hδ₀, normal⟩ :=
    exists_normalisedLandauStep_truncatedDomains_bounds (ι := ι) b htr hge p hp hpb σ hU
      (show 2 ≤ L by omega) hδ hη
  let P := ∑ i, ‖p i‖
  let T := (L : ℝ) ^ 2 * (5 * d * L * (2 * B₀))
  let S := (d * T + 2 * P * (q * T)) / η
  let m := min (τ / (T + 1)) (min (τ / (S + 1)) ((δ₀ / 2) / (q * T + 1)))
  have hb : 0 < B₀ := zero_lt_one.trans_le hB₀
  have hT : 0 ≤ T := by unfold T d; positivity
  have hS : 0 ≤ S := by unfold S P d; positivity
  have hm : 0 < m := by unfold m; positivity
  refine ⟨B₀, hB₀, min (min γ ε) (m / (1 + |c|)), by positivity,
    max ϱ₁ ϱ₂, max ν₁ ν₂, ?_⟩
  intro N K M _ ϱ hN hr X Ω k hΩ h0 hk H α e hα he hpos hsmall β t Δ reg U V W
    hW hu hv hdata w jet T' Q R E eqn nc
  have hab : α + β ≤ m := by
    have hh := (le_div_iff₀ (by positivity : 0 < 1 + |c|)).mp (le_of_le_min_right hsmall)
    have h := mul_le_mul_of_nonneg_right (le_abs_self c) hpos.le
    unfold β
    linarith only [hh, h, he]
  have bound (u v : ℝ) (hu : 0 ≤ u) (hv : m ≤ v / (u + 1)) :
      u * (α + β) ≤ v := by
    refine (mul_le_mul_of_nonneg_left hab hu).trans ?_
    have h := (le_div_iff₀ (by positivity : 0 < u + 1)).mp hv
    linarith only [h, hm]
  let x := (L : ℝ) ^ 2 * t
  let r := q * x
  let s := (d * x + 2 * P * r) / η
  have ex : x = T * (α + β) := by unfold x T t; ring
  have hx : x ≤ τ := ex.trans_le (bound T τ hT (min_le_left _ _))
  have hs : s ≤ τ := by
    have es : s = S * (α + β) := by unfold s r S; rw [ex]; ring
    exact es.trans_le (bound S τ hS ((min_le_right _ _).trans (min_le_left _ _)))
  have hrd : r < δ₀ := by
    unfold r
    rw [ex, ← mul_assoc]
    exact (bound _ _ (mul_nonneg hq hT)
      ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hδ₀)
  have hαε := (le_add_of_nonneg_right he).trans
    (le_of_le_min_right (le_of_le_min_left hsmall))
  refine step N K M ϱ (le_of_max_le_left hN) (le_of_max_le_left hr) Ω k hΩ h0 hk
    α e hα he hpos (le_of_le_min_left (le_of_le_min_left hsmall)) U V W hW hu hv hdata ?_
  intro j hj V' v Y _ _ heq _ _ hjet Ω' D Q' g hg F Z u V₁ TN R₀ logU err re 𝒞 ball _ _ hR
  obtain ⟨htarget, estimate⟩ := normal (le_of_max_le_right hN) (le_of_max_le_right hr)
    hΩ h0 H α U W k hα hαε hW hu x s r hx hs hrd (j + 1) hj V' v Y heq hjet
  exact estimate R₀ htarget hR

/-- The trace-orthogonal SU(n) instance needs no choice of colour action
or extension of the dual coordinates. -/
theorem exists_landauGauge_of_regular_plaquette_traceless
    (b : Module.Basis κ ℝ (tracelessSelfAdjoint n))
    {c₀ : ℂ} (hb : ∀ i j, ((b i : 𝔄) * b j).trace = if i = j then c₀ else 0)
    (hc : c₀ ≠ 0) (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let p := fun i ↦ c₀⁻¹ •
      ((traceLinearMap n ℂ ℂ) ∘ₗ LinearMap.mulLeft ℂ (b i : 𝔄)).toContinuousLinearMap
    let σ := tracelessAdjointColour b hb hc
    let d := (Fintype.card ι : ℝ)
    let c := 2 + ((L + Fintype.card ι * L : ℕ) : ℝ) + 512 * (d + 1) ^ 3 *
      (L : ℝ) ^ 3 / (1 - ((L : ℝ) ^ 2)⁻¹)
    ∃ B₀ ≥ 1, ∃ γ > 0, ∃ ϱ₀ : ℝ, ∃ ν : ℕ,
    ∀ (N K M : ℕ) [NeZero N] (ϱ : ℝ), ν ≤ N → ϱ₀ ≤ ϱ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (Ω : ℕ → Finset X) (k : ℕ), IsDomainSequence L N K M ϱ Ω → Ω 0 = univ → k ≤ K →
    let H := plaquetteDivergence (A := 𝔄) (fun μ ↦ (Pi.single μ 1 : X)) 1
    ∀ (α e : ℝ), 0 ≤ α → 0 ≤ e → 0 < α + e → α + e ≤ γ →
    let β := c * (α + e)
    let t := 5 * d * L * (2 * B₀) * (α + β)
    let Δ := truncatedDomains Ω
    let reg := fun j ↦ domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) (fun _ ↦ α)
      (Δ j) K Set.univ
    ∀ (U V : LevelField ι n L N K) (W : LatticeLink X ι → unitary 𝔄), toUnitaryLevelField U = W →
    W ∈ reg k → toUnitaryLevelField V ∈ reg k →
    (∀ (i : Fin (K + 1)) (l : ↥(retainedBonds L N K (Δ k) i)),
      ‖(mixedData (Δ k) V i l : 𝔄) - mixedData (Δ k) U i l‖ ≤ e) →
    let w := fun j l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K (Δ j) l
    let jet := fun j (Y : FineField ι 𝔄 L N K) ↦ ‖ofFun (covariantGradScaling
      (Pi.single · 1) W (w j) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun z ↦ w j z.1 ^ 2) (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : 𝔄))‖
    let T := fun l ↦ σ (W l)
    let Q := fun j ↦ cellKernelMatrix L K (Δ j)
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K (Δ j) W c z σ)
    let R := fun j ↦ multiscaleLandauProjection univ L K (Δ j) T (Q j) a
    let E := fun j Y ↦ R j *ᵥ (fun z ↦ p z.1.2
      (backgroundDivergence (Pi.single · 1) W Y z.1.1)) = 0
    let eqn := fun (V' : LevelField ι n L N K) (v : X → SU) Y ↦
      toUnitaryLevelField V' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Matrix.specialUnitaryGroup.toUnitary ∘ v) (twistField W Y)
    let nc := fun j (v : X → SU) Y ↦ ∀ i ≤ K, ∀ z ∈ levelSites L N K (Δ j) i,
      Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
        towerNewNormalizer contourFamily W (twistField W Y) i z = 1
    ∃ v Y, eqn V v Y ∧ nc k v Y ∧ E k Y ∧ jet k Y ≤ t := by
  obtain ⟨hCσ, hp, hpb, hσ, hU⟩ := tracelessAdjointColour_trace_coordinates b hb hc
  exact exists_landauGauge_of_regular_plaquette (ι := ι) b le_rfl le_rfl
    _ hp hpb _ hCσ hσ hU hL ha

end LatticeGauge.LargeField
