/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedBackground

/-!
# The analytic background minimises the exact one-step domain problem

Continuity gives strict plaquette and divergence bounds for the displayed
background. The global trace-action comparison supplies minimality against
every competitor in the domain class, with the carrier's Wilson normalization.
-/

@[expose] public section

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

/-- The selected backgrounds enter every open regularity class containing the flat field. -/
theorem eventually_selectedBackground_mem_domainRegularSet (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o)
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    {S : (LatticeLink (ι → ZMod (L * N)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ}
    (hS : ∀ l, Continuous fun U ↦ S U l) (hS1 : ∀ l, S 1 l = 0)
    {ε εl : ℕ → ℝ} (Ω : ℕ → Finset (ι → ZMod (L * N))) (k : ℕ)
    (Y : Set (ι → ZMod (L * N))) (hε : ∀ j ≤ k, 0 < ε j)
    (hεl : ∀ j ≤ k, 0 < εl j) :
    ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → tracelessSelfAdjoint n),
      toUnitaryField (selectedBackground n L N o G X) ∈
        domainRegularSet (Pi.single · 1) S L ε εl Ω k Y := by
  have hO := isOpen_domainRegularSet (Pi.single · 1) hS L ε εl Ω k Y
  have hC := continuous_toUnitaryField.continuousAt.comp
    (continuousAt_selectedBackground ho ho' hG)
  have h1 : toUnitaryField (selectedBackground n L N o G 0) = 1 := by
    rw [selectedBackground_zero ho ho' hG]
    rfl
  have hC' : Tendsto (fun X ↦ toUnitaryField (selectedBackground n L N o G X))
      (𝓝 0) (𝓝 1) := by
    simpa only [Function.comp_def, h1] using hC.tendsto
  exact hC'.eventually (hO.mem_nhds
    (one_mem_domainRegularSet _ hS1 (NeZero.pos L) Ω k Y hε hεl))

/-- At the extended map the analytic background minimises the exact divergence class
after one step, on every level of an arbitrary finite tower. -/
theorem eventually_isDomainMinimiser_selectedBackground_one_step [Nonempty n]
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ εB in 𝓝[>] (0 : ℝ),
      ∀ (ω ε₀ : ℝ) (m : ℕ), 0 < ε₀ → ε₀ * levelSpacing L 1 ^ 2 < ω →
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * (2 * (ε₀ * levelSpacing L 1 ^ 2)) < εB →
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 *
        (2 * (ε₀ * levelSpacing L 1 ^ 2)) < 1 / 2 →
      let T : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
        fun j U ↦ torusSpecialUnitaryExtendedBlockAverageMap r εB ω L (towerSize L N j) U
      ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod (towerSize L N m)) ι →
        tracelessSelfAdjoint n),
        IsDomainMinimiser (ι := ι) (n := n) (L := L) (N := N) (K := m + 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
          (fun _ ↦ ε₀) (fun _ ↦ ε₀)
          (truncatedDomains (fun _ ↦ Finset.univ) (m + 1 - m)) 1
          Set.univ (levelMixedField (K := m + 1) L N m
            (fun c ↦ specialUnitaryGroup.expI (X c)))
          (selectedBackground n L (towerSize L N m) o
            (barycentricCoarseLogC L (towerSize L N m) r) X) T := by
  filter_upwards [eventually_minimumHypotheses_extendedBlockAverageMap
      (ι := ι) (n := n) (L := L),
    eventually_selectedBackground_isMin_extendedBlockAverageMap (n := n) (L := L) ho ho']
    with r hH hM
  filter_upwards [hH, hM] with εB hH hM ω ε₀ m hε₀ hω hB hL T
  have hκ : 0 < ε₀ * levelSpacing L 1 ^ 2 :=
    mul_pos hε₀ (pow_pos (levelSpacing_pos (NeZero.pos L) 1) 2)
  have hG := (hH ω (towerSize L N m) _ hκ hω hB hL).1
  have hR := eventually_selectedBackground_mem_domainRegularSet ho ho' hG
    (continuous_plaquetteDivergence (Pi.single · 1) 1)
    (plaquetteDivergence_one (Pi.single · 1) 1)
    (truncatedDomains (L := L) (N := N) (K := m + 1) (fun _ ↦ Finset.univ) 1)
    1 Set.univ
    (fun _ _ ↦ hε₀) (fun _ _ ↦ hε₀)
  filter_upwards [hR, hM ω (towerSize L N m) _ hκ hω hB hL] with X hR hM
  let U : LevelField ι n L N (m + 1) :=
    selectedBackground n L (towerSize L N m) o (barycentricCoarseLogC L (towerSize L N m) r) X
  refine ⟨?_, ?_, fun W hW hTW ↦ ?_⟩
  · rw [Nat.add_sub_cancel_left]
    exact hR
  · exact (mixedData_truncatedDomains_univ_eq_levelMixedField_iff
      (m := m) (k := 0) _ _ T).2 hM.1
  · have hPW (p : LatticePlaquette (ι → ZMod (towerSize L N (m + 1))) ι) :
        ‖((plaquetteHolonomy (Pi.single · 1) W p : specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ ε₀ * levelSpacing L 1 ^ 2 := by
      have h := hW.1 p (LatticePlaquette.meets_univ _ _)
      change ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField W) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < _ at h
      rw [coe_plaquetteHolonomy_toUnitaryField (L := L) (N := towerSize L N m) W p] at h
      simp only [Nat.add_sub_cancel_left, plaquetteLayer,
        layer_steps_truncatedDomains_univ, max_self] at h
      exact h.le
    have hTW' := (mixedData_truncatedDomains_univ_eq_levelMixedField_iff
      (m := m) (k := 0) W _ T).1 hTW
    have hmin := (hM.2 W hPW hTW').1
    rw [coe_truncatedDomains_univ_zero]
    change domainWilsonAction Set.univ U ≤ domainWilsonAction Set.univ W
    rw [domainWilsonAction_univ (L := L) (N := N) (m := m + 1),
      domainWilsonAction_univ, levelWilsonAction_eq, levelWilsonAction_eq]
    exact mul_le_mul_of_nonneg_left hmin (by positivity)

end LatticeGauge.LargeField
