/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedDomainMinimum
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedStepCriticalAt

/-!
# Curved data for the last step on each leaf torus

Along the leaf's order of choice, the analytic one-link background minimises
the exact divergence class at nonflat mixed data. Its angle interval may
depend on the torus. Applying the existing conditional step-criticality
theorem gives an axial minimiser and the selected critical-average equality.
-/

@[expose] public section

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- Formula (A1), at the leaf's tolerances and threshold, supplies curved
minimisers on a positive punctured interval on each torus of depth `m + 1`. -/
theorem eventuallyChosenAt_isDomainMinimiser_singleLinkBackground (n : ℕ) (hn : 2 ≤ n) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L],
      let T : (j : ℕ) → LevelField (Fin 4) (Fin n) L 2 (j + 1) →
          LevelField (Fin 4) (Fin n) L 2 j :=
        fun j U ↦ torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L (towerSize L 2 j) U
      ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ a > 0, ∀ t : ℝ, 0 < |t| → |t| < a →
        let U : LevelField (Fin 4) (Fin n) L 2 (m + 1) :=
          singleLinkBackground L (towerSize L 2 m) (List.finRange 4)
            ⟨0, by omega⟩ ⟨1, by omega⟩ 0 𝔭.rBary t
        let V : LevelField (Fin 4) (Fin n) L 2 m :=
          Pi.mulSingle ⟨0, 0⟩
            (specialUnitaryGroup.expI (tracelessSelfAdjoint.diagonalSub
              ⟨0, by omega⟩ ⟨1, by omega⟩ t))
        let Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 (m + 1))) :=
          truncatedDomains (fun _ ↦ Finset.univ) (m + 1 - m)
        let Φ := levelMixedField (K := m + 1) L 2 m V
        IsDomainMinimiser (plaquetteDivergence (A := Matrix (Fin n) (Fin n) ℂ)
            (Pi.single · 1) 1) (fun _ ↦ 𝔭.ε₀) (fun _ ↦ 𝔭.ε₀) Ω 1 (Ω 0 : Set _) Φ U T ∧
          MixedCurvatureSmall Ω δ Φ ∧
          mixedHolonomy Ω Φ ⟨m, by omega⟩ ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
          (∀ q, ‖((plaquetteHolonomy (Pi.single · 1) U q :
            specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ <
              𝔭.ε₀ * levelSpacing L 1 ^ 2) ∧
          (∀ b, ‖plaquetteDivergence (Pi.single · 1) 1 (toUnitaryLevelField U) b‖ <
            𝔭.ε₀ * levelSpacing L 1 ^ 3) ∧
          ∃ q, plaquetteHolonomy (Pi.single · 1) U q ≠ 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply EventuallyChosenAt.of_eventuallyChosen
  iterate 4 refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_gt_atTop 0] with L hL _
  have : NeZero L := ⟨hL.ne'⟩
  filter_upwards [eventually_isDomainMinimiser_singleLinkBackground
    (ι := Fin 4) (n := Fin n) (L := L) (N := 2)
    (List.nodup_finRange 4) (fun μ ↦ List.mem_finRange μ)
    (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
    (μ := 0) (ν := 1) (by decide) le_rfl] with r h
  filter_upwards [h, self_mem_nhdsWithin] with εB h hεB
  have hω : 0 < thresholdOfTolerance (Fin 4) (Fin n) L εB := by
    unfold thresholdOfTolerance
    exact mul_pos (inv_pos.2 (contourToleranceFactor_pos L)) hεB
  have hc : ContinuousAt (fun c : ℝ ↦ c * levelSpacing L 1 ^ 2) 0 :=
    continuousAt_id.mul continuousAt_const
  have hB : ContinuousAt (fun c : ℝ ↦
      ((Fintype.card (Fin 4) * L : ℕ) : ℝ) ^ 2 *
        (2 * (c * levelSpacing L 1 ^ 2))) 0 :=
    continuousAt_const.mul (continuousAt_const.mul hc)
  have hC : ContinuousAt (fun c : ℝ ↦
      (((Fintype.card (Fin 4) + 1) * L : ℕ) : ℝ) ^ 2 *
        (2 * (c * levelSpacing L 1 ^ 2))) 0 :=
    continuousAt_const.mul (continuousAt_const.mul hc)
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ),
      c * levelSpacing L 1 ^ 2 < thresholdOfTolerance (Fin 4) (Fin n) L εB ∧
      ((Fintype.card (Fin 4) * L : ℕ) : ℝ) ^ 2 *
        (2 * (c * levelSpacing L 1 ^ 2)) < εB ∧
      (((Fintype.card (Fin 4) + 1) * L : ℕ) : ℝ) ^ 2 *
        (2 * (c * levelSpacing L 1 ^ 2)) < 1 / 2 := by
    filter_upwards [(hc.eventually_lt continuousAt_const (by simpa using hω)).filter_mono
        nhdsWithin_le_nhds,
      (hB.eventually_lt continuousAt_const (by simpa using hεB)).filter_mono
        nhdsWithin_le_nhds,
      (hC.eventually_lt (continuousAt_const (y := (1 / 2 : ℝ))) (by norm_num)).filter_mono
        nhdsWithin_le_nhds] with c h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  iterate 10 refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε₀ hs hε₀
  iterate 2 refine Eventually.of_forall fun _ ↦ ?_
  intro _ T m δ hδ
  exact h _ ε₀ δ m hε₀ hδ hs.1 hs.2.1 hs.2.2

/-- The curved-data premise of clause (1a) holds at `m = p - 1` on every leaf
torus. Its conditional theorem returns an axial minimiser at these same data. -/
theorem eventuallyChosenAt_exists_isDomainMinimiser_curved_extended (n : ℕ) (hn : 2 ≤ n) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L],
      let T : (j : ℕ) → LevelField (Fin 4) (Fin n) L 2 (j + 1) →
          LevelField (Fin 4) (Fin n) L 2 j :=
        fun j U ↦ torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L (towerSize L 2 j) U
      ∀ p : ℕ, 1 ≤ p → ∀ δ : ℝ, 0 < δ →
        let Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)) :=
          truncatedDomains (fun _ ↦ Finset.univ) (p - (p - 1))
        ∃ (Φ : MixedField (Fin 4) (Fin n) L 2 p Ω) (U : LevelField (Fin 4) (Fin n) L 2 p),
          MixedCurvatureSmall Ω δ Φ ∧
          mixedHolonomy Ω Φ ⟨p - 1, by omega⟩ ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
          IsDomainMinimiser (plaquetteDivergence (A := Matrix (Fin n) (Fin n) ℂ)
            (Pi.single · 1) 1) (fun _ ↦ 𝔭.ε₀) (fun _ ↦ 𝔭.ε₀) Ω (p - (p - 1))
              (Ω 0 : Set _) Φ U T ∧
          (fun b ↦ finestAverage L 2 (p - 1 + 1) U b T) =
            domainStepCritical L 2 (n := Fin n) 𝔭.ε₀ (fun _ ↦ Finset.univ) (p - 1) Φ T ∧
          ∀ x ∉ Set.range (torusBlockCenter L (towerSize L 2 (p - 1))),
            torusBlockIndex L (towerSize L 2 (p - 1)) x ∈
                domainCoarseSites (K := p) (fun _ ↦ Finset.univ) (p - 1) →
              levelContourVariable L 2 (p - 1)
                (domainStepCritical L 2 (n := Fin n) 𝔭.ε₀ (fun _ ↦ Finset.univ)
                  (p - 1) Φ T) x = 1 := by
  refine ((eventuallyChosenAt_isDomainMinimiser_singleLinkBackground n hn).and
    (eventuallyChosenAt_isDomainStepCritical_extended n)).mono fun L 𝔭 _ _ h ↦ ?_
  intro _ T p hp δ hδ Ω
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  obtain ⟨a, ha, hfamily⟩ := h.1 m δ hδ
  have ht : 0 < |a / 2| := by rw [abs_of_pos (by positivity : 0 < a / 2)]; positivity
  have hta : |a / 2| < a := by rw [abs_of_pos (by positivity : 0 < a / 2)]; linarith
  obtain ⟨hmin, hsmall, hcurve, _, _, _⟩ := hfamily (a / 2) ht hta
  let V : LevelField (Fin 4) (Fin n) L 2 m :=
    Pi.mulSingle ⟨0, 0⟩
      (specialUnitaryGroup.expI (tracelessSelfAdjoint.diagonalSub
        ⟨0, by omega⟩ ⟨1, by omega⟩ (a / 2)))
  let Φ := levelMixedField (K := m + 1) L 2 m V
  have hmin' : ∃ U, IsDomainMinimiser
      (plaquetteDivergence (A := Matrix (Fin n) (Fin n) ℂ) (Pi.single · 1) 1)
      (fun _ ↦ 𝔭.ε₀) (fun _ ↦ 𝔭.ε₀)
      (truncatedDomains (fun _ ↦ Finset.univ) (m + 1 - m)) (m + 1 - m)
      (truncatedDomains (ι := Fin 4) (L := L) (N := 2) (K := m + 1)
        (fun _ ↦ Finset.univ) (m + 1 - m) 0 : Set _) Φ U T := by
    refine ⟨singleLinkBackground L (towerSize L 2 m) (List.finRange 4)
      ⟨0, by omega⟩ ⟨1, by omega⟩ 0 𝔭.rBary (a / 2), ?_⟩
    simpa only [Nat.add_sub_cancel_left] using hmin
  obtain ⟨U, hU, hcrit, haxial⟩ := h.2 (m + 1) m (by omega) Φ hmin'
  refine ⟨Φ, U, ?_, ?_, ?_, ?_, ?_⟩
  · exact hsmall
  · exact hcurve
  · exact hU
  · exact hcrit
  · exact haxial

end LatticeGauge.LargeField
