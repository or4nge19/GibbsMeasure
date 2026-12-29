/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthSliceMinimum
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRegularity

/-!
# From bounds on a slice minimum to a domain minimiser

The incoming threshold is `A₀ e`. A weighted first jet bounded by `D e`
puts a slice minimum in the interior, where it is critical on the physical
fibre. A curl bound of the same order then gives a domain minimiser at
`B₅ e`. The output factor and the slice radius precede the tower.
-/

@[expose] public section

open Finset Filter Topology Matrix Metric Complex NormedSpace ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [Fintype n] [DecidableEq n] [Nonempty n] [Fintype κ] [DecidableEq κ]
  {L : ℕ} [NeZero L]

local notation "A" => Matrix n n ℂ
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The variational step for any prescribed incoming and estimate factors.
The second order estimate is needed only at an interior critical minimum.
All truncations share one closed ball. -/
theorem exists_isDomainMinimiser_of_landauSlice {𝔤 : Submodule ℝ A}
    (b : Module.Basis κ ℝ 𝔤) (htr : 𝔤 ≤ tracelessSelfAdjoint n)
    (hge : tracelessSelfAdjoint n ≤ 𝔤) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cσ * ‖(u : A) - 1‖)
    (hU : ∀ u i j, (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u (b j : A)))
    (hL : 2 ≤ L) {a A₀ D : ℝ} (ha : 0 < a) (hA : 0 < A₀) (hD : 0 < D) :
    ∃ B₅ ≥ A₀, ∃ B ≥ D, ∃ r > 0, ∃ ε > 0, B * ε < r ∧ ∃ ϱ₀ : ℝ, ∃ ν : ℕ,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ → ∀ k ≤ K,
    let X := ι → ZMod (towerSize L N K)
    let Δ := truncatedDomains Ω k
    let H : (LatticeLink X ι → unitary A) → LatticeLink X ι → A :=
      plaquetteDivergence (Pi.single · 1) 1
    ∀ e : ℝ, 0 < e → e ≤ ε →
    ∀ U : LevelField ι n L N K,
    let W := toUnitaryLevelField U
    W ∈ domainRegularSet (Pi.single · 1) H L (fun _ ↦ A₀ * e) (fun _ ↦ A₀ * e) Ω k
      (Ω 0 : Set X) →
    let w := fun l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K Δ l
    let Y := FineField ι A L N K
    let jet := fun y : Y ↦ ‖ofFun (covariantGradScaling (Pi.single · 1) W w
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun z ↦ w z.1 ^ 2)
      (fun _ ↦ sq_nonneg _)) (fun l ↦ (y l : A))‖
    let Q := cellKernelMatrix L K Δ (fun c z ↦ gaugeAverageKernel L N K contourFamily K Δ W c z σ)
    let R := multiscaleLandauProjection univ L K Δ (fun l ↦ σ (W l)) Q a
    let div := fun y : Y ↦ R *ᵥ fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W y q.1.1)
    let data := fun (y : Y) (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Δ i)) ↦
      towerNewCoord contourFamily W i y l.1
    let C := {y : Y | ∀ l, (y l : A) ∈ 𝔤}
    let act := fun y ↦ plaquetteAction (Pi.single · 1) (reTrace n) univ (twistField W y)
    ∀ s : ℝ, B * e < s → s ≤ r →
    let T := {y ∈ {y ∈ C | div y = 0} | jet y ≤ s ∧ data y = 0}
    IsCompact T ∧ (∃ y ∈ T, IsMinOn act T y) ∧
    ∀ y ∈ T, IsMinOn act T y → jet y ≤ D * e →
      IsCriticalConfiguration id act data C 0 y ∧
      IsLocalMinOn act (C ∩ {z | data z = 0}) y ∧
      ((∀ l, ‖curlAdjointCurl (Pi.single · 1) W 1 (fun j ↦ (y j : A)) l‖ ≤
        D * e * levelSpacing L (linkLayer (Pi.single · 1) K Δ l) ^ 3) →
        ∃ V, IsDomainMinimiser H (fun _ ↦ B₅ * e) (fun _ ↦ B₅ * e)
          Δ k (Ω 0 : Set X) (mixedData Δ U) V ∧
          domainWilsonAction Set.univ V = (Fintype.card n : ℝ)⁻¹ * act y) := by
  obtain ⟨B, hB, r, hr, γ, hγ, hBr, ϱ₁, ν, minimum⟩ :=
    exists_landauSlice_minimum (ι := ι) b htr hge p hp hpb σ hCσ hσ hU hL ha
  let B₅ := max (3 * A₀ + 18 * (L : ℝ) ^ 2 * D)
    (A₀ + D + 96 * Fintype.card ι * (L : ℝ) ^ 3 * D)
  have hAB : A₀ ≤ B₅ := (le_add_of_nonneg_right hD.le).trans
    ((le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _))
  have hB₅ := hA.trans_le hAB
  let ε := min (min (γ / B₅) (1 / A₀)) (min (r / (2 * D)) (1 / (4 * L * D)))
  have hε : 0 < ε := by unfold ε; positivity
  have hDr : D * ε < r := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * D)).mp
      (show ε ≤ r / (2 * D) from (min_le_right _ _).trans (min_le_left _ _))
    linarith only [hh, hr]
  have hBε : B₅ * ε ≤ γ := by
    rw [mul_comm, ← le_div_iff₀ hB₅]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hmax : max (B * B₅) D * ε < r := by
    rw [max_mul_of_nonneg _ _ hε.le, mul_assoc]
    exact max_lt ((mul_le_mul_of_nonneg_left hBε hB.le).trans_lt hBr) hDr
  refine ⟨B₅, hAB, max (B * B₅) D, le_max_right _ _, r, hr, ε, hε, hmax,
    max ϱ₁ (4 * L), ν, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg h0 k hk X Δ H e he heε U W hW w Y jet Q R div data C act s hs hsr T
  have hΔ : W ∈ domainRegularSet (Pi.single · 1) H L (fun _ ↦ A₀ * e)
      (fun _ ↦ A₀ * e) Δ K Set.univ := by
    rw [h0, Finset.coe_univ] at hW
    unfold Δ
    rwa [domainRegularSet_truncatedDomains hk, domainRegularSet_truncatedDomains_self]
  have hle := mul_le_mul_of_nonneg_right hAB he.le
  have hβ : B₅ * e ≤ γ := by
    rw [mul_comm, ← le_div_iff₀ hB₅]
    exact heε.trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨hc, hm, -, result⟩ := minimum hN (le_of_max_le_left hϱ) hg h0 k hk (B₅ * e)
    (mul_pos hB₅ he) hβ U (domainRegularSet_mono (fun _ ↦ hle) (fun _ ↦ hle) _ hΔ)
    s (by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le).trans hs.le) hsr
  refine ⟨hc, hm, ?_⟩
  intro y hy hmin hj
  obtain ⟨-, hvar, V, hact, -, hret⟩ := result y hy hmin
  have hi := hj.trans_lt ((mul_le_mul_of_nonneg_right (le_max_right _ _) he.le).trans_lt hs)
  refine ⟨(hvar hi).1, (hvar hi).2, ?_⟩
  intro hcurl
  have hw (l) : layerScale L K Δ l.site ≤ w l :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr (NeZero.pos L)) (le_max_left _ _)
  have hsmall : A₀ * e ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ hA]
    exact heε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht : 4 * (L * (D * e)) ≤ 1 := by
    rw [← mul_assoc, ← mul_assoc, mul_comm, ← le_div_iff₀ (by positivity)]
    exact heε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hz := twistField_mem_domainRegularSet_of_curlAdjointCurl
    (isDomainSequence_truncatedDomains hg k) (le_of_max_le_right hϱ)
    (mul_pos hA he).le hsmall hΔ (w := w)
    (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (v := fun z ↦ w z.1 ^ 2)
    (fun _ ↦ sq_nonneg _) hw (fun z ↦ pow_le_pow_left₀
      (layerScale_pos (NeZero.pos L) _).le (hw z.1) 2) y hj ht hcurl
  rw [h0, Finset.coe_univ]
  refine ⟨V, hret (domainRegularSet_mono (fun _ ↦ ?_) (fun _ ↦ ?_) _ hz), hact⟩
  · have hp : 3 * A₀ + 18 * (L : ℝ) ^ 2 * D ≤ B₅ := le_max_left _ _
    linarith only [mul_le_mul_of_nonneg_right hp he.le]
  · have hl : A₀ + D + 96 * Fintype.card ι * (L : ℝ) ^ 3 * D ≤ B₅ := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_right hl he.le]

end LatticeGauge.LargeField
