/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainBackgroundMinimum
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.NestedMinimumExtended

/-!
# An explicit curved minimiser on every one-step torus

The selected analytic background at a one-link traceless diagonal coarse
field minimises the exact divergence class at its own mixed data. Both the
retained data and the fine configuration have nonidentity plaquette holonomy.
The positive angle interval may depend on the torus.
-/

@[expose] public section

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

open Matrix.specialUnitaryGroup Matrix.tracelessSelfAdjoint

/-- At the retained level, a mixed field reads the entire coarse field. -/
theorem mixedLink_levelMixedField {K m : ℕ} (hm : m ≤ K) (W : LevelField ι n L N m) :
    mixedLink (truncatedDomains (fun _ ↦ Finset.univ) (K - m))
      (levelMixedField L N m W) ⟨m, by omega⟩ = W := by
  funext b
  unfold mixedLink
  rw [dite_eq_left (mem_retainedBonds_truncatedDomains_univ hm b)]
  simp [levelMixedField]

/-- Mixed plaquette holonomy at the retained level is the coarse holonomy. -/
theorem mixedHolonomy_levelMixedField {K m : ℕ} (hm : m ≤ K) (W : LevelField ι n L N m)
    (p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι) :
    mixedHolonomy (truncatedDomains (fun _ ↦ Finset.univ) (K - m))
      (levelMixedField L N m W) ⟨m, by omega⟩ p =
        plaquetteHolonomy (Pi.single · 1) W p := by
  rw [mixedHolonomy, mixedLink_levelMixedField hm]

/-- The retained plaquette of the one-link datum is the displayed diagonal exponential. -/
theorem coe_mixedHolonomy_levelMixedField_single_diagonalSub_base {K m : ℕ}
    (hm : m ≤ K) (hN : 2 ≤ towerSize L N m) (i j : n) {μ ν : ι}
    (hμν : μ < ν) (t : ℝ) :
    ((mixedHolonomy (truncatedDomains (fun _ ↦ Finset.univ) (K - m))
      (levelMixedField L N m
        (Pi.mulSingle ⟨0, μ⟩ (expI (diagonalSub i j t))))
      ⟨m, by omega⟩ ⟨0, μ, ν, hμν⟩ : specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
        diagonal fun k ↦ Complex.exp
          (Complex.I * ((Pi.single i t - Pi.single j t : n → ℝ) k : ℂ)) := by
  rw [mixedHolonomy_levelMixedField hm]
  exact plaquetteHolonomy_single_diagonalSub_base hN i j hμν t

/-- Formula (A1) is a global minimiser at nonflat data, throughout a positive
punctured interval, with the exact strict plaquette and divergence bounds. -/
theorem eventually_isDomainMinimiser_singleLinkBackground [Nonempty n]
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {i j : n} (hij : i ≠ j)
    {μ ν : ι} (hμν : μ < ν) (hN : 2 ≤ N) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ εB in 𝓝[>] (0 : ℝ),
      ∀ (ω ε₀ ε₁ : ℝ) (m : ℕ), 0 < ε₀ → 0 < ε₁ →
      ε₀ * levelSpacing L 1 ^ 2 < ω →
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (2 * (ε₀ * levelSpacing L 1 ^ 2)) < εB →
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 *
        (2 * (ε₀ * levelSpacing L 1 ^ 2)) < 1 / 2 →
      let T : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
        fun j U ↦ torusSpecialUnitaryExtendedBlockAverageMap r εB ω L (towerSize L N j) U
      ∃ a > 0, ∀ t : ℝ, 0 < |t| → |t| < a →
        let U : LevelField ι n L N (m + 1) :=
          singleLinkBackground L (towerSize L N m) o i j μ r t
        let V : LevelField ι n L N m :=
          Pi.mulSingle ⟨0, μ⟩ (expI (diagonalSub i j t))
        let Ω : ℕ → Finset (ι → ZMod (towerSize L N (m + 1))) :=
          truncatedDomains (fun _ ↦ Finset.univ) (m + 1 - m)
        let Φ := levelMixedField (K := m + 1) L N m V
        IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
            (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω 1 (Ω 0 : Set _) Φ U T ∧
          MixedCurvatureSmall Ω ε₁ Φ ∧
          mixedHolonomy Ω Φ ⟨m, by omega⟩ ⟨0, μ, ν, hμν⟩ ≠ 1 ∧
          (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ < ε₀ * levelSpacing L 1 ^ 2) ∧
          (∀ b, ‖plaquetteDivergence (Pi.single · 1) 1 (toUnitaryLevelField U) b‖ <
            ε₀ * levelSpacing L 1 ^ 3) ∧
          ∃ p, plaquetteHolonomy (Pi.single · 1) U p ≠ 1 := by
  filter_upwards [eventually_isDomainMinimiser_selectedBackground_one_step
      (N := N) (n := n) (L := L) ho ho',
    eventually_exists_isOpen_flat_continuousOn_torusSpecialUnitaryExtendedBlockAverageMap
      (ι := ι) (n := n) (L := L)] with r hM hF
  filter_upwards [hM, hF] with εB hM hF ω ε₀ ε₁ m hε₀ hε₁ hω hB hL T
  have hX : Tendsto (fun t : ℝ ↦
      (Pi.single ⟨0, μ⟩ (diagonalSub i j t) :
        LatticeLink (ι → ZMod (towerSize L N m)) ι → tracelessSelfAdjoint n))
      (𝓝 0) (𝓝 0) := by
    simpa only [diagonalSub_zero, Pi.single_zero] using
      (continuous_single_diagonalSub (N := towerSize L N m) i j μ).tendsto 0
  obtain ⟨a₀, ha₀, hball⟩ := Metric.eventually_nhds_iff.1
    (hX.eventually (hM ω ε₀ m hε₀ hω hB hL))
  refine ⟨min a₀ (min Real.pi ε₁), lt_min ha₀ (lt_min Real.pi_pos hε₁), ?_⟩
  intro t ht hta U V Ω Φ
  have ht₀ : |t| < a₀ := hta.trans_le (min_le_left _ _)
  have htπ : |t| < Real.pi := hta.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht₁ : |t| < ε₁ := hta.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hmin := hball (by simpa only [Real.dist_eq, sub_zero] using ht₀)
  rw [expI_single_diagonalSub] at hmin
  have hQ : 2 ≤ towerSize L N m := by
    rw [towerSize_eq]
    exact hN.trans (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
  have hcoarse : plaquetteHolonomy (Pi.single · 1) V ⟨0, μ, ν, hμν⟩ ≠ 1 := by
    rw [plaquetteHolonomy_mulSingle_base (Pi.single · 1) hμν
      (pi_single_ne_zero hQ ν)]
    exact expI_diagonalSub_ne_one hij ht htπ
  have hU : IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
      (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω 1 (Ω 0 : Set _) Φ U T := by
    rw [coe_truncatedDomains_univ_zero]
    exact hmin
  refine ⟨hU, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mixedCurvatureSmall_levelMixedField_iff (by omega) ε₁ V).2 fun p ↦
      (norm_plaquetteHolonomy_single_diagonalSub_sub_one_le hQ i j μ t p).trans_lt ht₁
  · rw [mixedHolonomy_levelMixedField (by omega)]
    exact hcoarse
  · intro p
    have h := hU.1.1 p (by simp [Ω, truncatedDomains, LatticePlaquette.Meets])
    change ‖((plaquetteHolonomy (Pi.single · 1)
      (toUnitaryField (L := L) (N := towerSize L N m) U) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < _ at h
    rw [coe_plaquetteHolonomy_toUnitaryField (L := L) (N := towerSize L N m) U p] at h
    simp only [Ω, Nat.add_sub_cancel_left, plaquetteLayer,
      layer_steps_truncatedDomains_univ, max_self] at h
    exact h
  · intro b
    have h := hU.1.2 b (by simp [Ω, truncatedDomains, LatticeLink.Meets])
    simp only [Ω, Nat.add_sub_cancel_left, linkLayer,
      layer_steps_truncatedDomains_univ, max_self] at h
    exact h
  · by_contra hn
    push Not at hn
    have hω0 : 0 < ω :=
      (mul_pos hε₀ (pow_pos (levelSpacing_pos (NeZero.pos L) 1) 2)).trans hω
    obtain ⟨D, hD, hflat, hcont⟩ := hF ω hω0 (towerSize L N m)
    have hav := (mixedData_truncatedDomains_univ_eq_levelMixedField_iff
      (m := m) (k := 0) U V T).1 hmin.2.1
    have hav' : torusSpecialUnitaryExtendedBlockAverageMap r εB ω L
        (towerSize L N m) U = V := hav
    have hp := (hflat U hn).2 ⟨0, μ, ν, hμν⟩
    rw [hav'] at hp
    exact hcoarse hp

end LatticeGauge.LargeField
