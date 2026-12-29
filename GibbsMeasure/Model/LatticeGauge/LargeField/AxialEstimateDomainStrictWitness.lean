/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialEstimateDomainRegimeWitness
public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistPremiseWitness

/-!
# The strict axial-gauge estimate at two different fields

A gauge transformation within `δ` of `1` moves the mixed data by at most `2 δ`
(`norm_mixedData_gaugeTransform_sub_le`), so a small gauge transform of a curved field of the
regularity class meets the premises of `exists_threshold_norm_finestAverage_sub_lt` with `a₁ > 0`
and `α + a₁ ≤ α₀` (`exists_premises_threshold_lt_of_ne`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **The mixed data move by at most `2 δ` under a gauge transformation within `δ` of `1`**: the
averages are covariant (`finestAverage_gaugeTransform`) and `‖a b c⁻¹ - b‖ ≤ ‖a - 1‖ + ‖c - 1‖`. -/
theorem norm_mixedData_gaugeTransform_sub_le {L N K : ℕ} [NeZero L] [NeZero N]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (U : LevelField ι n L N K)
    (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ) {δ : ℝ}
    (hu : ∀ x, ‖(u x : Matrix n n ℂ) - 1‖ ≤ δ) (i : Fin (K + 1))
    (b : ↥(retainedBonds L N K Ω i)) :
    ‖(mixedData Ω (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i
      b : Matrix n n ℂ) - mixedData Ω U i b‖ ≤ 2 * δ := by
  have e : mixedData Ω (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
      i b = u (towerLift L N K i b.1.site) * mixedData Ω U i b *
        (u (towerLift L N K i (b.1.target (Pi.single · 1))))⁻¹ :=
    congrFun (finestAverage_gaugeTransform (Nat.lt_succ_iff.1 i.2) u U) b.1
  have h := CStarRing.norm_coe_unitary_mul_mul_inv_sub_le
    (Matrix.specialUnitaryGroup.toUnitary (u (towerLift L N K i b.1.site)))
    (Matrix.specialUnitaryGroup.toUnitary (mixedData Ω U i b))
    (Matrix.specialUnitaryGroup.toUnitary (u (towerLift L N K i (b.1.target (Pi.single · 1)))))
  rw [← map_inv, ← map_mul, ← map_mul, ← e] at h
  have h1 := hu (towerLift L N K i b.1.site)
  have h2 := hu (towerLift L N K i (b.1.target (Pi.single · 1)))
  calc _ ≤ _ := h
    _ ≤ δ + δ := add_le_add h1 h2
    _ = 2 * δ := by ring

/-- **Joint witness of the premises of `exists_threshold_norm_finestAverage_sub_lt` at `U ≠ U₀`**,
for every `α₀ > 0`: `Ω_1` the cube `[0, 2)²`, `U₀` curved, `U` its gauge transform by `e^{itσ¹}`
at `(2, 0) ∉ Ω_1`, `t = min (α₀ / 16) 1`, `a₁ = 4 t` (`norm_mixedData_gaugeTransform_sub_le`).
Exercises: (i) premise satisfiability; (iii) non-degeneracy: `U ≠ U₀`, `U₀` is curved, `0 ∈ Ω_1`
and `0 < a₁ ≤ α₀`. Regime-dependent: `α + a₁ ≤ α₀`, met by small `α` and `t`. -/
theorem exists_premises_threshold_lt_of_ne (α₀ : ℝ) (hα₀ : 0 < α₀) :
    ∃ (Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 2 3 1))) (α a₁ : ℝ)
      (U₀ U : LevelField (Fin 2) (Fin 2) 2 3 1),
      IsDomainSequence 2 3 1 1 6 Ω ∧ ((Fintype.card (Fin 2) : ℝ) + 1) * ((2 : ℕ) : ℝ) ≤ 6 ∧
      0 ≤ α ∧ 0 < a₁ ∧ a₁ ≤ α₀ ∧ 0 < α + a₁ ∧ α + a₁ ≤ α₀ ∧
      IsDomainRelativeAxial (1 / 4) Ω U₀ U ∧
      (∀ (i : Fin (1 + 1)) (b : ↥(retainedBonds 2 3 1 Ω i)),
        ‖(mixedData Ω U i b : Matrix (Fin 2) (Fin 2) ℂ) - mixedData Ω U₀ i b‖ ≤ a₁) ∧
      toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1) (fun _ _ ↦ 0) 2 (fun _ ↦ α)
        (fun _ ↦ 1) Ω 1 Set.univ ∧
      toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) (fun _ _ ↦ 0) 2 (fun _ ↦ α)
        (fun _ ↦ 1) Ω 1 Set.univ ∧
      U ≠ U₀ ∧ plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧
      (0 : Fin 2 → ZMod (towerSize 2 3 1)) ∈ Ω 1 := by
  have h3 : (0 : ℝ) < 3 * (α₀ / 2) := by linarith
  obtain ⟨α, s, hα0, hCα, -, -, hs0, hs1, hsin, hsα⟩ :=
    exists_pos_witness_constants (1 / (3 * (α₀ / 2))) 1 (one_div_pos.2 h3).le one_pos
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h3] at hCα
  obtain ⟨Ω, hΩ, hp, h0⟩ := exists_isDomainSequence_cube_two
  have hls : (α : ℝ) * levelSpacing 2 1 ^ 2 = α / 4 := by
    simp only [levelSpacing]
    push_cast
    ring
  obtain ⟨U₀, hU₀, hcurv⟩ : ∃ U₀ : LevelField (Fin 2) (Fin 2) 2 3 1,
      toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1) (fun _ _ ↦ 0) 2 (fun _ ↦ α)
        (fun _ ↦ 1) Ω 1 Set.univ ∧
      plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 :=
    ⟨_, toUnitaryLevelField_pauliChar_mem_domainRegularSet (L := 2) (N := 3) (K := 1)
      (by norm_num) hs0 hs1 hα0.le Ω 1 Set.univ (by rw [hls]; exact hsα),
      plaquetteHolonomy_pauliChar_ne_one _ hsin 0⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (α₀ / 16) 1 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact lt_min (by linarith) one_pos
  have ht1 : t ≤ 1 := by rw [ht]; exact min_le_right _ _
  have htα : t ≤ α₀ / 16 := by rw [ht]; exact min_le_left _ _
  have hsint : Real.sin t ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_gt_three])).ne'
  have hg : Matrix.pauliChar 0 t ≠ 1 := fun he ↦
    Matrix.pauliChar_zero_mul_pauliChar_one_ne hsint (by rw [he]; simp)
  obtain ⟨u, hu⟩ : ∃ u : (Fin 2 → ZMod (towerSize 2 3 1)) → Matrix.specialUnitaryGroup (Fin 2) ℂ,
      u = fun y ↦ if y = ![2, 0] then Matrix.pauliChar 0 t else 1 := ⟨_, rfl⟩
  have hu1 : ∀ y ∈ Ω 1, u y = 1 := fun y hy ↦ by
    rw [hu]
    exact ite_eq_right fun he : y = ![2, 0] ↦ hp (he ▸ hy)
  have hne : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U₀ ≠ U₀ := by
    rw [hu]
    exact gaugeTransform_ite_ne_self (μ := 0) _ (by decide) hg U₀
  have hub : ∀ y, ‖(u y : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 2 * t := fun y ↦ by
    rw [hu]
    dsimp only
    split_ifs
    · exact Matrix.norm_pauliChar_sub_one_le 0 ht0.le ht1
    · rw [OneMemClass.coe_one, sub_self, norm_zero]
      linarith
  have hU : toUnitaryLevelField
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U₀) ∈
        domainRegularSet (Pi.single · 1) (fun _ _ ↦ 0) 2 (fun _ ↦ α) (fun _ ↦ 1) Ω 1 Set.univ :=
    (toUnitaryLevelField_gaugeTransform_mem_domainRegularSet_iff
      (S := fun _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ)) (fun _ _ _ ↦ rfl) u U₀).2 hU₀
  have hax := isDomainRelativeAxial_gaugeTransform_of_forall_mem hΩ
    (by norm_num : (0 : ℝ) < 1 / 4) U₀ u hu1
  exact ⟨Ω, α, 2 * (2 * t), U₀, _, hΩ, by norm_num, hα0.le, by linarith, by linarith,
    by linarith, by linarith, hax, fun i b ↦ norm_mixedData_gaugeTransform_sub_le Ω U₀ u hub i b,
    hU₀, hU, hne, hcurv, h0⟩

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.norm_mixedData_gaugeTransform_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.norm_mixedData_gaugeTransform_sub_le

/-- info:
'LatticeGauge.LargeField.exists_premises_threshold_lt_of_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_premises_threshold_lt_of_ne
