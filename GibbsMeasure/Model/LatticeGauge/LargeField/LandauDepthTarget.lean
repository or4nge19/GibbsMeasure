/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthInstance
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone
public import GibbsMeasure.Model.LatticeGauge.MultiscaleConeSpacing
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquette

/-!
# The target for a normalised Landau step

When one layer is added, every newly retained site has a centre retained at the
previous depth. Thus the previous normalisation cancels all but one factor of
the tower normaliser. The cone estimate controls that factor uniformly in depth.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

open Multiscale

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- A site retained after one more step was retained already or has its block centre
in the preceding retained set. The second alternative identifies the new layer. -/
theorem mem_levelSites_truncatedDomains_or_blockCenter (hΩ : IsDomainSequence L N K M ϱ Ω)
    {i j : ℕ} (hi : i ≤ K) {z : ι → ZMod (towerSize L N i)}
    (hz : z ∈ levelSites L N K (truncatedDomains Ω (j + 1)) i) :
    z ∈ levelSites L N K (truncatedDomains Ω j) i ∨
      K - i = j + 1 ∧ i < K ∧ torusBlockCenter L (towerSize L N i) z ∈
        levelSites L N K (truncatedDomains Ω j) (i + 1) := by
  obtain ⟨x, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) hi z
  obtain ⟨hx, hx'⟩ := ((isDomainSequence_truncatedDomains hΩ (j + 1)).towerIndex_mem_levelSites_iff
    hi x).1 hz
  by_cases hj : K - i ≤ j
  · left
    rw [truncatedDomains_of_le (hj.trans (Nat.le_succ _))] at hx
    refine ((isDomainSequence_truncatedDomains hΩ j).towerIndex_mem_levelSites_iff hi x).2
      ⟨by rwa [truncatedDomains_of_le hj], fun hpos hy ↦ hx' hpos ?_⟩
    rw [truncatedDomains_of_le (Nat.succ_le_succ hj)]
    exact (show truncatedDomains Ω j (K - i + 1) ⊆ Ω (K - i + 1) from by
      unfold truncatedDomains
      split
      · exact le_rfl
      · exact empty_subset _) hy
  have he : K - i = j + 1 := by
    by_contra hn
    simp [truncatedDomains, show ¬ K - i ≤ j + 1 by omega] at hx
  have hi' : i < K := by omega
  rw [truncatedDomains_of_le he.le] at hx
  refine Or.inr ⟨he, hi', ?_⟩
  rw [show j = K - (i + 1) by omega]
  apply mem_levelSites_succ_of_mem_domainCoarseSites hΩ hi'
  rw [torusBlockIndex_torusBlockCenter]
  exact mem_image_of_mem _ hx

/-- Only the last step correction contributes to the target on newly retained sites. -/
theorem norm_mul_towerNewNormalizer_sub_one_le_of_stepNewGauge
    (hΩ : IsDomainSequence L N K M ϱ Ω) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (W V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (v : (ι → ZMod (towerSize L N K)) → unitary A) {j : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω j) i,
      v (towerLift L N K i z) * towerNewNormalizer F W V i z = 1)
    (hθ : ∀ i < K, K - i = j + 1 → ∀ z ∈ levelSites L N K (truncatedDomains Ω (j + 1)) i,
      ‖(stepNewGauge F L (towerSize L N i) (levelFieldN A L N K W (i + 1))
        (towerNewAverage F W V (i + 1)) z : A)‖ ≤ r) :
    ∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω (j + 1)) i,
      ‖((v (towerLift L N K i z) * towerNewNormalizer F W V i z : unitary A) : A) - 1‖ ≤ r := by
  intro i hi z hz
  rcases mem_levelSites_truncatedDomains_or_blockCenter hΩ hi hz with ho | ⟨he, hi', hc⟩
  · simpa [hv i hi z ho] using hr
  rw [mul_towerNewNormalizer_eq_expUnitary_of_mul_eq_one F W V v hi' z (hv _ hi' _ hc)]
  exact (Unitary.norm_expUnitary_sub_one_le _).trans (hθ i hi' he z hz)

variable (A) in
/-- Uniform target bound from a weighted link estimate on the incoming perturbation and
a plaquette estimate at the new depth. The cone can lose one layer at its boundary. -/
theorem exists_norm_mul_towerNewNormalizer_sub_one_le [Nonempty ι] [Nontrivial A]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ τ > 0, ∃ C ≥ 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω →
      ∀ (j : ℕ) (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (v : (ι → ZMod (towerSize L N K)) → unitary A)
        (Y : FineField ι A L N K) (t : ℝ),
      let Δ := truncatedDomains Ω (j + 1)
      let V := twistField W Y
      0 ≤ t → t ≤ τ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Δ p.site ^ 2) →
      (∀ l, (L : ℝ) ^ linkLayer (Pi.single · 1) K Δ l * ‖(Y l : A)‖ ≤ t) →
      (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω j) i,
        v (towerLift L N K i z) * towerNewNormalizer contourFamily W V i z = 1) →
      ∀ i ≤ K, ∀ z ∈ levelSites L N K Δ i,
        ‖((v (towerLift L N K i z) * towerNewNormalizer contourFamily W V i z :
          unitary A) : A) - 1‖ ≤ C * t := by
  obtain ⟨q, hq, a, ha, δ, hδ, H⟩ :=
    exists_norm_stepNewGauge_towerNewAverage_twistField_le_of_cone_of_ball (ι := ι) A hL
  let R : ℝ := 6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L
  let ν := 4 + 2 * (coarsePlaquetteRadius ι L + 1)
  have hν : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * ν :=
    le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left ν (NeZero.pos L))
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have h1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr (NeZero.pos L)
  refine ⟨ν, max (2 * R * L) (2 * ((Fintype.card ι : ℝ) + 1) * L),
    a / (L : ℝ) ^ 2, by positivity, δ / L, by positivity, q * L, by positivity, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hΩ j W v Y t Δ V ht htδ hW hY hv
  have hd := isDomainSequence_truncatedDomains hΩ (j + 1)
  refine norm_mul_towerNewNormalizer_sub_one_le_of_stepNewGauge hΩ _ W V v
    (by positivity) hv ?_
  intro i hi _ z hz
  let μ : ι := Classical.ofNonempty
  let c : LatticeLink (ι → ZMod (towerSize L N i)) ι := ⟨z, μ⟩
  have hc : layer K Δ (towerCorner L N K i c.site) = K - i :=
    ((mem_levelSites_towerIndex_iff hd hi.le _).mp (by
      rw [towerIndex_towerCorner hi.le]
      exact hz)).2
  have hs : layerScale L K Δ (towerCorner L N K i c.site) = (L : ℝ) ^ (K - i) := by
    rw [layerScale, hc]
  let e := L * t / (L : ℝ) ^ (K - i)
  have he : 0 ≤ e := by unfold e; positivity
  have heq : (L : ℝ) ^ (K - i) * e = L * t :=
    mul_div_cancel₀ _ (by positivity)
  have hsmall : (L : ℝ) ^ (K - i) * e ≤ δ := by
    rw [heq, mul_comm]
    exact (le_div_iff₀ hl).mp htδ
  refine (H ν hν (by unfold ν; omega) N K hN W i c a ((L : ℝ) ^ i) ha.le le_rfl
    (by positivity) le_rfl ?_ Y e he ?_ hsmall i le_rfl hi z ?_).trans ?_
  · intro p hp
    have hr : torusDist (towerCorner L N K i c.site) p.site ≤
        R * layerScale L K Δ (towerCorner L N K i c.site) := by
      rw [hs, torusDist_comm]
      exact hp
    refine (hW p).trans ((div_layerScale_sq_le_of_torusDist_le (show 1 ≤ L from NeZero.one_le)
      hd.isMultiscaleGeometry.nested hd.separated_of_one_le (by unfold R; positivity)
        ((le_max_left _ _).trans hϱ) hr (by positivity)).trans_eq ?_)
    rw [hs, mul_div_cancel₀ _ (by positivity),
      show (L : ℝ) ^ K = (L : ℝ) ^ i * (L : ℝ) ^ (K - i) by
        rw [← pow_add, Nat.add_sub_cancel' hi.le]]
    field_simp
  · intro l hlc _
    have hb := levelSpacing_linkLayer_le_of_towerIndex_mem hd ((le_max_right _ _).trans hϱ)
      hi.le c (by rw [hc]; omega) (b := l) hlc
    have hy : ‖(Y l : A)‖ ≤ t * levelSpacing L (linkLayer (Pi.single · 1) K Δ l) := by
      rw [levelSpacing, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact hY l
    exact hy.trans ((mul_le_mul_of_nonneg_left hb ht).trans_eq (by
      unfold e
      rw [div_eq_mul_inv]
      ring))
  · rw [towerIndex_self]
    exact mem_insert_self _ _
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h1 (show K - (i + 1) ≤ K - i by omega)) he).trans_eq heq) hq

end LatticeGauge.LargeField
