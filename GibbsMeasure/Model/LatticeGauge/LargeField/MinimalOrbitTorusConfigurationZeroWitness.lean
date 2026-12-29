/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitTorusConfigurationZero
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedDomainMinimum

/-!
# A curved joint witness of the leaf at depth `0`

T. Bałaban, CMP 102 (1985) 277–309, Theorem 1 (p. 279) at `k = 0`, with the data (7) (p. 278)
of a curved `SU(2)` field. `exists_minimalOrbit_and_unique_criticalOrbit_zero` takes `0 < ε₁`,
`1 ≤ B₃`, `2(|ι| - 1) ≤ B₃` and (7) at `ε₁` for the data of the domains truncated after `0` steps.
Here all four hold together at data whose plaquette holonomy is not `1`: on the torus
`(ℤ/4)^2` (`L = N = 2`, `K = 1`, `Ω_j` the torus), the field equal to the diagonal
`exp (i diag(1/2, -1/2))` on the link `⟨0, e₀⟩` and to `1` elsewhere.

* `exists_minimalOrbit_and_unique_criticalOrbit_zero_curved_witness`: the premises at that
  instance, the curvature of the data, and the conclusion (the minimal configuration and its
  criticality in every window `ε₀ ≥ B₃ ε₁`) at a minimal configuration whose plaquette holonomy is
  not `1` either.
-/

@[expose] public section

open Matrix.specialUnitaryGroup Matrix.tracelessSelfAdjoint
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- **A curved joint witness of CMP 102b Theorem 1 at depth `0`**
(`exists_minimalOrbit_and_unique_criticalOrbit_zero`; T. Bałaban, CMP 102 (1985) 277–309,
Theorem 1, p. 279, at `k = 0`; (7), p. 278). Exercises: (iii) non-degeneracy. On the torus
`(ℤ/4)^2` (`L = N = 2`, `K = 1`, the domains the whole torus), for the `SU(2)` field `V` equal to
`exp (i diag(1/2, -1/2))` on the link `⟨0, e₀⟩` and `1` elsewhere and its data `Φ` after `0`
steps, at `ε₁ = 1`, `B₃ = 2 = max(1, 2(|ι| - 1))`: the premises `0 < ε₁`, `1 ≤ B₃`,
`2(|ι| - 1) ≤ B₃` and (7) hold together, the mixed holonomy of `Φ` on the plaquette
`⟨0, e₀, e₁⟩` is not `1` (curved data), and the theorem gives a minimal configuration `U` in the
space (8), critical in the space (6) at every `ε₀ ≥ B₃ ε₁`, whose holonomy on that plaquette is
not `1` (`U = V`: at depth `0` the data fix every link). -/
theorem exists_minimalOrbit_and_unique_criticalOrbit_zero_curved_witness :
    ∃ (ε₁ B₃ : ℝ)
      (Φ : MixedField (Fin 2) (Fin 2) 2 2 1 (truncatedDomains (fun _ ↦ Finset.univ) 0))
      (U : LevelField (Fin 2) (Fin 2) 2 2 1),
      0 < ε₁ ∧ 1 ≤ B₃ ∧ 2 * ((Fintype.card (Fin 2) : ℝ) - 1) ≤ B₃ ∧
      MixedCurvatureSmall (truncatedDomains (fun _ ↦ Finset.univ) 0) ε₁ Φ ∧
      mixedHolonomy (truncatedDomains (fun _ ↦ Finset.univ) 0) Φ (Fin.last 1)
        ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧
      IsMinimalConfiguration
        (domainWilsonAction ((Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1))) :
          Set (Fin 2 → ZMod (towerSize 2 2 1))))
        (mixedData (truncatedDomains (fun _ ↦ Finset.univ) 0))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1) 2
          (fun _ ↦ B₃ * ε₁) (fun _ ↦ B₃ * ε₁) (truncatedDomains (fun _ ↦ Finset.univ) 0) 0
          ((Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1))) :
            Set (Fin 2 → ZMod (towerSize 2 2 1)))).preimage toUnitaryLevelField) Φ U ∧
      (∀ ε₀ : ℝ, B₃ * ε₁ ≤ ε₀ →
        IsCriticalConfiguration
          (fun (W : LevelField (Fin 2) (Fin 2) 2 2 1) l ↦ (W l : Matrix (Fin 2) (Fin 2) ℂ))
          (domainWilsonAction ((Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1))) :
            Set (Fin 2 → ZMod (towerSize 2 2 1))))
          (mixedData (truncatedDomains (fun _ ↦ Finset.univ) 0))
          ((domainRegularSet (Pi.single · 1)
            (plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1) 2
            (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains (fun _ ↦ Finset.univ) 0) 0
            ((Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1))) :
              Set (Fin 2 → ZMod (towerSize 2 2 1)))).preimage toUnitaryLevelField) Φ U) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 := by
  have hN : 2 ≤ towerSize 2 2 1 := by decide
  have ht : 0 < |(1 / 2 : ℝ)| := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
  have htπ : |(1 / 2 : ℝ)| < Real.pi := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [Real.pi_gt_three]
  have ht1 : |(1 / 2 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
  set V : LevelField (Fin 2) (Fin 2) 2 2 1 :=
    Pi.mulSingle (⟨0, 0⟩ : LatticeLink (Fin 2 → ZMod (towerSize 2 2 1)) (Fin 2))
      (expI (diagonalSub (0 : Fin 2) 1 (1 / 2))) with hVdef
  have hV : plaquetteHolonomy (Pi.single · 1) V ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 := by
    rw [hVdef, plaquetteHolonomy_mulSingle_base (Pi.single · 1) Fin.zero_lt_one
      (pi_single_ne_zero hN 1)]
    exact expI_diagonalSub_ne_one (by decide) ht htπ
  have hΦ : MixedCurvatureSmall (truncatedDomains (fun _ ↦ Finset.univ) 0) 1
      (levelMixedField (K := 1) 2 2 1 V) :=
    (mixedCurvatureSmall_levelMixedField_iff (K := 1) le_rfl 1 V).2 fun p ↦
      (norm_plaquetteHolonomy_single_diagonalSub_sub_one_le hN 0 1 0 (1 / 2) p).trans_lt ht1
  have hΦc : mixedHolonomy (truncatedDomains (fun _ ↦ Finset.univ) 0)
      (levelMixedField (K := 1) 2 2 1 V) (Fin.last 1) ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 :=
    fun hc ↦ hV ((mixedHolonomy_levelMixedField (K := 1) le_rfl V
      ⟨0, 0, 1, Fin.zero_lt_one⟩).symm.trans hc)
  obtain ⟨U, hmin, hcrit⟩ := exists_minimalOrbit_and_unique_criticalOrbit_zero
    (Ω := fun _ ↦ Finset.univ) (ε₁ := 1) (B₃ := 2) one_pos (by norm_num) (by norm_num)
    (levelMixedField (K := 1) 2 2 1 V) hΦ
  have hUV : U = V := by
    funext b
    have hb : b ∈ retainedBonds 2 2 1 (truncatedDomains (fun _ ↦ Finset.univ) 0) (Fin.last 1) :=
      mem_retainedBonds_truncatedDomains_zero_last_of_meets
        (Or.inl (Finset.mem_coe.2 (Finset.mem_univ _)))
    have h1 := congrFun (congrFun hmin.2.1 (Fin.last 1)) ⟨b, hb⟩
    change finestAverage 2 2 1 U b = levelMixedField (K := 1) 2 2 1 V (Fin.last 1) ⟨b, hb⟩ at h1
    rw [finestAverage_self_apply] at h1
    rw [h1]
    simp [levelMixedField]
  refine ⟨1, 2, levelMixedField (K := 1) 2 2 1 V, U, one_pos, by norm_num, by norm_num, hΦ, hΦc,
    hmin, fun ε₀ h ↦ (hcrit ε₀ h).1, ?_⟩
  rw [hUV]
  exact hV

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_minimalOrbit_and_unique_criticalOrbit_zero_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_minimalOrbit_and_unique_criticalOrbit_zero_curved_witness
