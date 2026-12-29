/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.SourceFreezing

/-!
# Witnesses for quantitative source freezing

A nonzero, nonconstant source on two distinct metric points satisfies the local source
class and the freezing estimate for an evaluation observable. Adjacent plaquettes realize
these coordinates. Counterexamples show the need for holomorphy and Lipschitz contraction.
-/

@[expose] public section

noncomputable section

open LatticeGauge LatticeGauge.LargeField Set Metric
open scoped NNReal Real

namespace FreezingWitness

local notation "P" => {x : ℝ // x ∈ ({(1 : ℝ), 2} : Finset ℝ)}
local notation "c₀" => (⟨1, by simp⟩ : P)
local notation "c₁" => (⟨2, by simp⟩ : P)
local notation "w₀" => (fun p : P ↦ ((p : ℝ) : ℂ) / 100)
local notation "F₁" => (fun v : P → ℂ ↦ v c₁)

/-- The nonzero local source satisfies the actual printed class at the coarse scale. -/
theorem source_mem : w₀ ∈ sourceClass 4 1 1 1 1 1 := by
  have hr : sourceRadius 4 1 1 1 = 5 / 4 := by norm_num [sourceRadius]
  simp only [sourceClass, Function.lipschitzBall, Set.mem_ofPred_eq]
  refine ⟨?_, (1 / 100 : NNReal), by norm_num [sourceLipschitzRadius],
    LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  · rw [hr]
    apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 5 / 4)).mpr
    rintro ⟨p, hp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  · rcases p with ⟨p, hp⟩
    rcases q with ⟨q, hq⟩
    change dist ((p : ℂ) / 100) ((q : ℂ) / 100) ≤ (1 / 100 : ℝ) * dist p q
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> norm_num [dist_eq_norm]

/-- The freezing theorem at a nonzero, nonconstant source and a nonconstant observable. -/
theorem source_freezing_witness :
    w₀ c₀ ≠ 0 ∧ w₀ c₀ ≠ w₀ c₁ ∧ F₁ w₀ ≠ F₁ (Function.const P (w₀ c₀)) ∧
      ‖F₁ w₀ - F₁ (Function.const P (w₀ c₀))‖ ≤
        2 * sourceRadius 4 1 1 0 * 4 ^ (((0 : ℝ) - 1) / 2) *
          (1 + (4 * Metric.diam (univ : Set P)) / (10 : ℝ)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have hf : AnalyticOnNhd ℂ F₁ (sourceClass 4 1 1 1 1 0) :=
    fun v _ ↦ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P ↦ ℂ) c₁).analyticAt v
  have hb : ∀ v ∈ sourceClass 4 1 1 1 1 0, ‖F₁ v‖ ≤ sourceRadius 4 1 1 0 :=
    fun v hv ↦ (norm_le_pi_norm v c₁).trans hv.1.le
  simpa using norm_sub_le_of_sourceClass (L := 4) (ρ := 1) (M := 1)
    (by norm_num) (by norm_num) (by norm_num) 1 (j := 0) (k := 1) (K' := 1)
    (by omega) (by omega) hf hb source_mem c₀

/-- The two source coordinates are realized by the existing barycentre of adjacent plaquettes. -/
theorem barycentre_coordinates_witness :
    let p₀ := LatticePlaquette.ofNe (0 : Fin 2 → ZMod 2) (by decide : (0 : Fin 2) ≠ 1)
    let p₁ := LatticePlaquette.ofNe (Pi.single 0 1 : Fin 2 → ZMod 2)
      (by decide : (0 : Fin 2) ≠ 1)
    rectBarycentre (𝔫 := fun _ : Fin 2 ↦ 2) 1 p₀ 0 = 1 ∧
      rectBarycentre (𝔫 := fun _ : Fin 2 ↦ 2) 1 p₁ 0 = 2 := by
  norm_num [rectBarycentre, LatticePlaquette.ofNe, ZMod.cast_eq_val,
    ZMod.val_one_eq_one_mod]

/-- The witness uses the actual diameter of its two distinct metric points. -/
theorem diam_le_one : Metric.diam (univ : Set P) ≤ 1 := by
  apply Metric.diam_le_of_forall_dist_le (by norm_num)
  rintro ⟨p, hp⟩ _ ⟨q, hq⟩ _
  change dist p q ≤ 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> norm_num [Real.dist_eq]

/-- Without holomorphy a bounded observable can change by one across an arbitrarily short
source interpolation; the remaining radii and Lipschitz hypotheses are satisfied. -/
theorem holomorphy_falsifier :
    ∃ G : (P → ℂ) → ℂ,
      (∀ v, ‖G v‖ ≤ 1) ∧ w₀ ∈ Function.lipschitzBall 1 (1 / 40) ∧
        ¬ ‖G w₀ - G (Function.const P (w₀ c₀))‖ ≤
          2 * (1 : ℝ) * (1 / 40) * (1 + Metric.diam (univ : Set P)) := by
  classical
  let G : (P → ℂ) → ℂ := fun v ↦ if v c₁ = v c₀ then 0 else 1
  refine ⟨G, ?_, ?_, ?_⟩
  · intro v
    dsimp [G]
    split_ifs <;> norm_num
  · obtain ⟨_, c, hc, hl⟩ := source_mem
    refine ⟨(pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr ?_, c, ?_, hl⟩
    · rintro ⟨p, hp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> norm_num
    · simpa [sourceLipschitzRadius] using hc
  · have he : ‖G w₀ - G (Function.const P (w₀ c₀))‖ = 1 := by norm_num [G]
    rw [he]
    intro h
    linarith [diam_le_one]

/-- Holomorphy and a uniform bound do not replace the smaller Lipschitz constraint. -/
theorem lipschitz_contraction_falsifier :
    let v : P → ℂ := fun p ↦ (((p : ℝ) - 1 : ℝ) : ℂ) / 2
    AnalyticOnNhd ℂ F₁ (Function.lipschitzBall 2 1) ∧
      (∀ u ∈ Function.lipschitzBall 2 1, ‖F₁ u‖ ≤ 2) ∧ ‖v‖ < 1 ∧
        ¬ ‖F₁ v - F₁ (Function.const P (v c₀))‖ ≤
          2 * (2 : ℝ) * (1 / 40) * (1 + Metric.diam (univ : Set P)) := by
  dsimp only
  refine ⟨fun v _ ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P ↦ ℂ) c₁).analyticAt v,
    fun v hv ↦ (norm_le_pi_norm v c₁).trans hv.1.le, ?_, ?_⟩
  · apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
    rintro ⟨p, hp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  · norm_num
    linarith [diam_le_one]

end FreezingWitness
