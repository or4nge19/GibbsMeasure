/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialEstimateDomainRegime
public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialEstimateDomainWitness

/-!
# Joint witnesses of the axial-gauge estimate below a threshold

For every threshold `α₀ > 0`, on the `SU(2)` tower `d = L = 2`, `N = 3`, `K = 1`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- **Joint witness of the premises of `exists_threshold_norm_finestAverage_sub_le` at `U ≠ U₀`**
for every `α₀ > 0`: `exists_premises_mem_domainRegularSet_of_ne` at `C₀ = 1 / (3 α₀)`.
Exercises: (i); (iii) `U ≠ U₀`, `U₀` curved; `a₁ = 2` is the trivial `SU(2)` bound. -/
theorem exists_premises_threshold_of_ne (α₀ : ℝ) (hα₀ : 0 < α₀) :
    ∃ (Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 2 3 1))) (α : ℝ)
      (U₀ U : LevelField (Fin 2) (Fin 2) 2 3 1),
      IsDomainSequence 2 3 1 1 6 Ω ∧ ((Fintype.card (Fin 2) : ℝ) + 1) * ((2 : ℕ) : ℝ) ≤ 6 ∧
      0 ≤ α ∧ α ≤ α₀ ∧ IsDomainRelativeAxial (1 / 4) Ω U₀ U ∧
      (∀ (i : Fin (1 + 1)) (b : ↥(retainedBonds 2 3 1 Ω i)),
        ‖(mixedData Ω U i b : Matrix (Fin 2) (Fin 2) ℂ) - mixedData Ω U₀ i b‖ ≤ 2) ∧
      toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1) (fun _ _ ↦ 0) 2 (fun _ ↦ α)
        (fun _ ↦ 1) Ω 1 Set.univ ∧
      toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) (fun _ _ ↦ 0) 2 (fun _ ↦ α)
        (fun _ ↦ 1) Ω 1 Set.univ ∧
      U ≠ U₀ ∧ plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧
      (0 : Fin 2 → ZMod (towerSize 2 3 1)) ∈ Ω 1 := by
  have h3 : (0 : ℝ) < 3 * α₀ := by linarith
  obtain ⟨Ω, α, U₀, U, hΩ, hϱ, hα, hCα, -, -, hax, hdata, hU₀, hU, hne, hcurv, h0⟩ :=
    exists_premises_mem_domainRegularSet_of_ne (1 / (3 * α₀)) 1 (one_div_pos.2 h3).le one_pos
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h3] at hCα
  exact ⟨Ω, α, U₀, U, hΩ, hϱ, hα, by linarith, hax, hdata, hU₀, hU, hne, hcurv, h0⟩

/-- **Joint witness of the premises of `exists_threshold_norm_finestAverage_sub_lt`** at `U = U₀`
(said first: the estimate is trivial there), for every `α₀ > 0`, `a₁ = α₀ / 2`.
Exercises: (i); (iii) `U₀` is curved. -/
theorem exists_premises_threshold_lt_of_eq (α₀ : ℝ) (hα₀ : 0 < α₀) :
    ∃ (α a₁ : ℝ) (U₀ : LevelField (Fin 2) (Fin 2) 2 3 1),
      IsDomainSequence 2 3 1 1 6 (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) ∧
      ((Fintype.card (Fin 2) : ℝ) + 1) * ((2 : ℕ) : ℝ) ≤ 6 ∧ 0 ≤ α ∧ 0 ≤ a₁ ∧ 0 < α + a₁ ∧
      α + a₁ ≤ α₀ ∧
      IsDomainRelativeAxial (1 / 4)
        (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) U₀ U₀ ∧
      (∀ (i : Fin (1 + 1)) (b : ↥(retainedBonds 2 3 1
          (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) i)),
        ‖(mixedData (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) U₀ i b :
          Matrix (Fin 2) (Fin 2) ℂ) -
          mixedData (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) U₀ i b‖ ≤ a₁) ∧
      toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1) (fun _ _ ↦ 0) 2 (fun _ ↦ α)
        (fun _ ↦ 1) (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) 1 Set.univ ∧
      plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 := by
  have h3 : (0 : ℝ) < 3 * (α₀ / 2) := by linarith
  obtain ⟨α, U₀, hΩ, hϱ, hα, hCα, -, -, hax, hdata, hU₀, hcurv⟩ :=
    exists_premises_mem_domainRegularSet_of_eq (1 / (3 * (α₀ / 2))) 1 (one_div_pos.2 h3).le
      one_pos
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h3] at hCα
  exact ⟨α, α₀ / 2, U₀, hΩ, hϱ, hα, by linarith, by linarith, by linarith, hax,
    fun i b ↦ (hdata i b).trans (by linarith), hU₀, hcurv⟩

/-- **Joint witness of the premises of
`exists_threshold_norm_finestAverage_sub_le_truncatedDomains`** at `U = U₀` (said first), for every
`α₀ > 0`, at the frame's separation: `m = 1`, `r = 4`, `ϱ₀ = 0`, `ϱ = 32`, `K = k = 1`.
Exercises: (i); (iii) `U₀` is curved. -/
theorem exists_premises_threshold_truncatedDomains_of_eq (α₀ : ℝ) (hα₀ : 0 < α₀) :
    ∃ (α : ℝ) (U₀ : LevelField (Fin 2) (Fin 2) 2 3 1),
      2 ≤ 2 ^ 1 ∧ ⌈(0 : ℝ)⌉₊ + 4 + 2 * Fintype.card (Fin 2) * 2 ≤ 2 ^ 4 ∧
      IsDomainSequence 2 3 1 1 ((2 ^ 4 * 2 ^ 1 : ℕ) : ℝ)
        (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) ∧
      0 ≤ α ∧ α ≤ α₀ ∧
      IsDomainRelativeAxial (1 / 4)
        (truncatedDomains (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) 1) U₀ U₀ ∧
      (∀ (i : Fin (1 + 1)) (b : ↥(retainedBonds 2 3 1
          (truncatedDomains (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) 1) i)),
        ‖(mixedData (truncatedDomains (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1))))
          1) U₀ i b : Matrix (Fin 2) (Fin 2) ℂ) -
          mixedData (truncatedDomains (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1))))
            1) U₀ i b‖ ≤ 0) ∧
      toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1) (fun _ _ ↦ 0) 2 (fun _ ↦ α)
        (fun _ ↦ 1)
        (truncatedDomains (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) 1) 1
        ((univ : Finset (Fin 2 → ZMod (towerSize 2 3 1))) :
          Set (Fin 2 → ZMod (towerSize 2 3 1))) ∧
      plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 := by
  have h3 : (0 : ℝ) < 3 * α₀ := by linarith
  obtain ⟨α, s, hα0, hCα, -, -, hs0, hs1, hsin, hsα⟩ :=
    exists_pos_witness_constants (1 / (3 * α₀)) 1 (one_div_pos.2 h3).le one_pos
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h3] at hCα
  have hls : (α : ℝ) * levelSpacing 2 1 ^ 2 = α / 4 := by
    simp only [levelSpacing]
    push_cast
    ring
  refine ⟨α, fun l ↦ if l.dir = 0 then Matrix.pauliChar 0 s else Matrix.pauliChar 1 s,
    by norm_num, by norm_num, isDomainSequence_univ 1 1 _, hα0.le, by linarith,
    isDomainRelativeAxial_self (by norm_num) _ _, fun _ _ ↦ by simp, ?_,
    plaquetteHolonomy_pauliChar_ne_one _ hsin 0⟩
  exact toUnitaryLevelField_pauliChar_mem_domainRegularSet (by norm_num) hs0 hs1 hα0.le _ 1 _
    (by rw [hls]; exact hsα)

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_premises_threshold_of_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_premises_threshold_of_ne

/-- info:
'LatticeGauge.LargeField.exists_premises_threshold_lt_of_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_premises_threshold_lt_of_eq

/-- info:
'LatticeGauge.LargeField.exists_premises_threshold_truncatedDomains_of_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_premises_threshold_truncatedDomains_of_eq
