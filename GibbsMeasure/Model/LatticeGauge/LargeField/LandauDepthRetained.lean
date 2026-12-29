/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthDatum
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthQuadratic
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitBackground
public import GibbsMeasure.Model.LatticeGauge.LargeField.NestedMinimum

/-!
# The linear datum in the Landau estimate

The logarithm of the corrected datum and the holomorphic coordinate of the
twisted field have the same argument. Comparing with the linear row therefore
costs only the quadratic remainder on the two blocks, also on entering rows.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- The linear datum at every retained bond, for a unitary field in normalised
gauge. Only the background needs a plaquette estimate for this comparison. -/
theorem exists_norm_towerBlockSumAverage_le_of_normaliser (A : Type*) [CStarAlgebra A]
    [FiniteDimensional ℂ A] [Nontrivial A] (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ δ > 0, ∃ τ > 0, ∃ C ≥ 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (v : (ι → ZMod (towerSize L N K)) → unitary A)
      (Y : FineField ι A L N K) (β S : ℝ), 0 ≤ β → β ≤ δ → 0 ≤ S → S ≤ τ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε / layerScale L K Ω p.site ^ 2) →
    (∀ l, layerScale L K Ω l.site * ‖(Y l : A)‖ ≤ S) →
    let V := twistField W Y
    let U := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v V
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      v (towerLift L N K i z) * towerNewNormalizer contourFamily W V i z = 1) →
    (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ‖(levelFieldN A L N K U i b.1 : A) - levelFieldN A L N K W i b.1‖ < β) →
    ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ‖(towerBlockSumAverage contourFamily W i Y b.1 : A)‖ <
        2 * Fintype.card ι * L * β + C * S ^ 2 := by
  obtain ⟨ν, ϱ₀, ε, hε, τ, hτ, C, hC, HQ⟩ :=
    exists_norm_towerNewCoordC_sub_towerBlockSumAverage_le_of_retained (ι := ι) A hL
  obtain ⟨δ, hδ, HD⟩ := exists_norm_correctedDatum_lt_of_normaliser (ι := ι) A hL
  refine ⟨ν, max ϱ₀ (2 * Fintype.card ι * L), ε, hε, δ, hδ, τ, hτ, C, hC, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hΩ hroot W v Y β S hβ hβδ hS hSτ hW hY V U hnc hu i b
  obtain ⟨hU, hQ⟩ := HQ hN ((le_max_left _ _).trans hϱ) hΩ W Y S hS hSτ hW hY i b
  obtain ⟨hd, he⟩ := HD hΩ hroot ((le_max_right _ _).trans hϱ) contourFamily
    isContourChoice_contourFamily W V v β hβ hβδ hnc hu i b
  have ht : ‖towerNewCoordC contourFamily W i (fun l ↦ (Y l : A)) b.1‖ <
      2 * Fintype.card ι * L * β := by
    rw [towerNewCoordC, ← hU, Unitary.val_toUnits_apply, he]
    exact hd
  rw [norm_sub_rev] at hQ
  exact (norm_le_norm_sub_add _ _).trans_lt
    ((add_lt_add_of_le_of_lt hQ ht).trans_eq (add_comm _ _))

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
local notation "A" => Matrix n n ℂ

/-- The retained linear row bound from the two regular fields and their mixed
data. The radii are independent of the volume, depth and choice of observable. -/
theorem exists_norm_towerBlockSumAverage_le_of_mixedData (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ δ > 0, ∃ τ > 0, ∃ C ≥ 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (U V : LevelField ι n L N K) (v : X → unitary A)
      (Y : FineField ι A L N K) (α β S : ℝ), 0 ≤ α → α ≤ ε → 0 ≤ β → β ≤ δ → 0 ≤ S → S ≤ τ →
    ∀ (H : (LatticeLink X ι → unitary A) → LatticeLink X ι → A) (εl : ℕ → ℝ),
    let W := toUnitaryLevelField U
    let reg := domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) εl Ω K Set.univ
    W ∈ reg → toUnitaryLevelField V ∈ reg →
    (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ‖(mixedData Ω V i b : A) - mixedData Ω U i b‖ < β) →
    toUnitaryLevelField V = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) v (twistField W Y) →
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      v (towerLift L N K i z) * towerNewNormalizer contourFamily W (twistField W Y) i z = 1) →
    (∀ l, layerScale L K Ω l.site * ‖(Y l : A)‖ ≤ S) →
    ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ‖(towerBlockSumAverage contourFamily W i Y b.1 : A)‖ <
        2 * Fintype.card ι * L * β + C * S ^ 2 := by
  obtain ⟨ν, ϱ₀, ε, hε, δ, hδ, τ, hτ, C, hC, HQ⟩ :=
    exists_norm_towerBlockSumAverage_le_of_normaliser (ι := ι) A hL
  obtain ⟨a, ha, HD⟩ := exists_toUnitary_mixedData_eq_levelFieldN_of_plaquette
    (ι := ι) (n := n) hL
  refine ⟨ν, max ϱ₀ (2 * Fintype.card ι * L), min ε a, lt_min hε ha, δ, hδ, τ, hτ, C, hC, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hΩ hroot X U V v Y α β S hα hαε hβ hβδ hS hSτ H εl W reg
    hW hV hd heq hnc hY
  have cmp (Z : LevelField ι n L N K) (hz : toUnitaryLevelField Z ∈ reg) :=
    HD hΩ ((le_max_right _ _).trans hϱ) Z α hα (hαε.trans (min_le_right _ _)) (fun p ↦ by
      have hh := (hz.1 p (LatticePlaquette.meets_univ _ p)).le
      rw [plaquetteHolonomy_toUnitaryLevelField] at hh
      exact hh)
  refine HQ hN ((le_max_left _ _).trans hϱ) hΩ hroot W v Y β S hβ hβδ hS hSτ
    (norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet NeZero.one_le
      hε.le (fun _ _ ↦ hαε.trans (min_le_left _ _)) hW) hY hnc ?_
  intro i b
  rw [← heq, ← cmp V hV i b, show W = toUnitaryLevelField U from rfl, ← cmp U hW i b]
  exact hd i b

end LatticeGauge.LargeField
