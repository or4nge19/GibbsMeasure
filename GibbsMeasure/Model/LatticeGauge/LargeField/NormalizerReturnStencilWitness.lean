/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnStencil
public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialEstimateDomainWitness

/-!
# Witness of the cone premises from the regularity class

A curved `SU(2)` field of the class meets the premises of the loop bound on the layer blocks.
-/

@[expose] public section

open Finset
open scoped Real Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- **Joint witness of the premises of
`norm_pathHolonomy_blockLoopWord_sub_one_le_of_mem_domainRegularSet_of_layer`** on the `SU(2)`
tower `d = L = 2`, `N = 15`, `K = 1`, `Ω_j` the torus; the last conjunct applies it.
Exercises: (i) premise satisfiability; (iii) the field has a plaquette `≠ 1`. Regime-dependent:
`432 κ² L² α ≤ 1/3`; the separation holds at every `ϱ` here (no site lies outside `Ω_j`). -/
theorem exists_curved_norm_pathHolonomy_blockLoopWord_sub_one_le :
    ∃ (α : ℝ) (U₀ : LevelField (Fin 2) (Fin 2) 2 15 1), 0 < α ∧
      432 * (π * (Fintype.card (Fin 2) + 1) * (2 * Fintype.card (Fin 2) + 3)) ^ 2 *
        (((2 : ℕ) : ℝ) ^ 2 * α) ≤ 1 / 3 ∧
      IsDomainSequence 2 15 1 1 (2 * (((Fintype.card (Fin 2) : ℝ) + 1) *
        (3 * ((Fintype.card (Fin 2) : ℝ) + 1) + 5 * ((2 : ℕ) : ℝ) + 2)) * ((2 : ℕ) : ℝ))
        (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 1)))) ∧
      toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1) (fun _ _ ↦ 0) 2 (fun _ ↦ α)
        (fun _ ↦ 1) (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 1)))) 1 Set.univ ∧
      plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧
      ∀ (x : Fin 2 → ZMod (towerSize 2 15 1)) (j : ℕ),
        1 - Multiscale.layer 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 1)))) x ≤ j →
        j < 1 → ∀ c : LatticeLink (Fin 2 → ZMod (towerSize 2 15 j)) (Fin 2),
        towerIndex 2 15 j (1 - Multiscale.layer 1
            (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 1)))) x) c.site =
          towerIndex 2 15 1 (1 - Multiscale.layer 1
            (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 1)))) x) x →
        ∀ τ ∈ loopIndex (ι := Fin 2) 2,
          ‖((pathHolonomy (Pi.single · 1) (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) 2 15 1
            (toUnitaryLevelField U₀) (j + 1)) (torusBlockCenter 2 (towerSize 2 15 j) c.site)
            (blockLoopWord 2 c.dir τ.2.1 τ.2.2) : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
              Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
            8 * (Fintype.card (Fin 2) + 1) ^ 2 * (((2 : ℕ) : ℝ) ^ 2 * α) := by
  obtain ⟨α, s, hα0, hCα, -, -, hs0, hs1, hsin, hsα⟩ := exists_pos_witness_constants
    (432 * (π * (Fintype.card (Fin 2) + 1) * (2 * Fintype.card (Fin 2) + 3)) ^ 2 *
      ((2 : ℕ) : ℝ) ^ 2) 1 (by positivity) one_pos
  have hC : 432 * (π * (Fintype.card (Fin 2) + 1) * (2 * Fintype.card (Fin 2) + 3)) ^ 2 *
      (((2 : ℕ) : ℝ) ^ 2 * α) ≤ 1 / 3 :=
    (le_of_eq (by ring)).trans hCα
  have hΩ : IsDomainSequence 2 15 1 1 (2 * (((Fintype.card (Fin 2) : ℝ) + 1) *
      (3 * ((Fintype.card (Fin 2) : ℝ) + 1) + 5 * ((2 : ℕ) : ℝ) + 2)) * ((2 : ℕ) : ℝ))
      (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 1)))) :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  have hls : (α : ℝ) * levelSpacing 2 1 ^ 2 = α / 4 := by
    simp only [levelSpacing]
    push_cast
    ring
  have hU₀ := toUnitaryLevelField_pauliChar_mem_domainRegularSet (L := 2) (N := 15) (K := 1)
    (by norm_num) hs0 hs1 hα0.le (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 1)))) 1
    Set.univ (by rw [hls]; exact hsα)
  refine ⟨α, _, hα0, hC, hΩ, hU₀, plaquetteHolonomy_pauliChar_ne_one _ hsin 0,
    fun x j hxj hjK c hc τ hτ ↦ ?_⟩
  exact norm_pathHolonomy_blockLoopWord_sub_one_le_of_mem_domainRegularSet_of_layer (by norm_num)
    (by norm_num) hΩ rfl le_rfl hα0.le hC (Set.subset_univ _) hU₀ x hxj hjK c hc hτ

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_curved_norm_pathHolonomy_blockLoopWord_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_curved_norm_pathHolonomy_blockLoopWord_sub_one_le
