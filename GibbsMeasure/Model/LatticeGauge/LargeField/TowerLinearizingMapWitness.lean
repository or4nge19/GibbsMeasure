/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMap

/-!
# A domain sequence with two populated levels

The hypotheses of `towerFlatLinearizingMap_spec` (and of every statement of lane BAL-P4 at the
(0.4) chart) quantify over domain sequences of every depth. The witness
`towerFlatLinearizingMap_spec_hypotheses` takes every domain to be the whole torus: then only the
coarsest level carries rows (RV80 F1). Here a witness in which the change of variables is
genuinely multiscale: depth `K = 1`, `Ω₀` the torus and `Ω₁` one block of side `L` (CMP 102b
(152), CMP 99 (1.3)–(1.6)); both layers occur, both levels carry retained rows — the coarse level
on the bonds of the block of `Ω₁`, the fine level on the fine bonds away from it — for every
separation `ϱ`, every `L ≥ 1`, with `2 (R + 1) ≤ L N` and a complete axial order.

## Main statements

* `towerFlatLinearizingMap_spec_hypotheses_two_levels`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **Witness of the hypotheses of `towerFlatLinearizingMap_spec` with two populated levels**
(RV80 F1, owed since BAL-P4 r1): for every block side `L ≥ 1` and separation `ϱ`, with
`N = 2 (R + 1)` there is a domain sequence of depth `1` (`Ω₀` the torus, `Ω₁` the block of side
`L` at the corner `0`, cubes of side `M = 1`) such that `2 (R + 1) ≤ L N`, sites of both layers
`0` and `1` occur, the retained rows of BOTH levels are nonempty, and the list of all directions
is a complete axial order without repetitions. -/
theorem towerFlatLinearizingMap_spec_hypotheses_two_levels [Nonempty ι] (hL : 1 ≤ L) (ϱ : ℝ) :
    ∃ N : ℕ, ∃ _ : NeZero N, ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
      IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
      (∃ x, Multiscale.layer 1 Ω x = 0) ∧ (∃ x, Multiscale.layer 1 Ω x = 1) ∧
      (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
      ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o := by
  classical
  obtain ⟨μ₀⟩ := ‹Nonempty ι›
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * (coarsePlaquetteRadius ι L + 1) := ⟨_, rfl⟩
  have hN2 : 2 * L + 2 ≤ N := by
    rw [hN, coarsePlaquetteRadius]
    nlinarith [Fintype.card_pos (α := ι)]
  have : NeZero N := ⟨by omega⟩
  have hLN : L + 1 < towerSize L N 1 := by
    change L + 1 < L * N
    nlinarith
  -- the block of side `L` at the corner `0`
  obtain ⟨B, hB⟩ : ∃ B : Finset (ι → ZMod (towerSize L N 1)),
      B = univ.filter fun x ↦ ∀ μ, (x μ).val < L := ⟨_, rfl⟩
  have hmemB (x : ι → ZMod (towerSize L N 1)) : x ∈ B ↔ ∀ μ, (x μ).val < L := by
    rw [hB]
    simp
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
      Ω = fun j ↦ if j = 0 then univ else B := ⟨_, rfl⟩
  have hΩ0 : Ω 0 = univ := by rw [hΩdef]; simp
  have hΩ1 : Ω 1 = B := by rw [hΩdef]; simp
  have hΩ : IsDomainSequence L N 1 1 ϱ Ω := by
    refine ⟨fun j hj ↦ ?_, fun j hj x y hxy hx ↦ ?_, fun j hj x hx ↦ ?_⟩
    · obtain rfl : j = 0 := by omega
      rw [hΩ0]
      exact subset_univ _
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
      · rw [hΩ0]
        exact mem_univ _
      · rw [hΩ1, hmemB] at hx ⊢
        intro μ
        have h1 := hxy μ
        rw [one_mul, pow_one] at h1
        have hx0 : (x μ).val / L = 0 := Nat.div_eq_of_lt (hx μ)
        rw [hx0, eq_comm, Nat.div_eq_zero_iff] at h1
        omega
    · obtain rfl : j = 0 := by omega
      rw [hΩ0] at hx
      exact absurd (mem_univ x) hx
  -- the layers: `1` on the block, `0` off it
  have hlayer1 (x : ι → ZMod (towerSize L N 1)) (hx : x ∈ B) : Multiscale.layer 1 Ω x = 1 := by
    unfold Multiscale.layer
    exact Nat.findGreatest_eq (by rw [hΩ1]; exact hx)
  have hlayer0 (x : ι → ZMod (towerSize L N 1)) (hx : x ∉ B) : Multiscale.layer 1 Ω x = 0 := by
    unfold Multiscale.layer
    refine Nat.findGreatest_eq_zero_iff.2 fun k hk hk1 ↦ ?_
    obtain rfl : k = 1 := by omega
    rw [hΩ1]
    exact hx
  -- a fine site off the block, and its neighbour in the direction `μ₀`
  obtain ⟨y, hy⟩ : ∃ y : ι → ZMod (towerSize L N 1), y = fun _ ↦ (L : ZMod (towerSize L N 1)) :=
    ⟨_, rfl⟩
  have hyB : y ∉ B := by
    rw [hmemB, hy]
    intro h
    have h1 := h μ₀
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at h1
    exact lt_irrefl _ h1
  have hy'B : y + Pi.single μ₀ 1 ∉ B := by
    rw [hmemB, hy]
    intro h
    have h1 := h μ₀
    have e : (L : ZMod (towerSize L N 1)) + 1 = ((L + 1 : ℕ) : ZMod (towerSize L N 1)) := by
      push_cast
      ring
    rw [Pi.add_apply, Pi.single_eq_same, e, ZMod.val_natCast, Nat.mod_eq_of_lt hLN] at h1
    omega
  have h0B : (0 : ι → ZMod (towerSize L N 1)) ∈ B := by
    rw [hmemB]
    intro μ
    rw [Pi.zero_apply, ZMod.val_zero]
    omega
  have hinner0 : levelInnerSites L N 1 Ω ((0 : Fin (1 + 1)) : ℕ) = ∅ := by
    rw [levelInnerSites, image_eq_empty, filter_eq_empty_iff]
    intro x _ h
    have h0 : ((0 : Fin (1 + 1)) : ℕ) = 0 := rfl
    rw [h0] at h
    have := Multiscale.layer_le 1 Ω x
    omega
  refine ⟨N, inferInstance, Ω, hΩ, by rw [hN]; nlinarith, ⟨y, hlayer0 y hyB⟩,
    ⟨0, hlayer1 0 h0B⟩, ⟨⟨towerIndex L N 1 0 0, μ₀⟩, mem_retainedBonds.2 ⟨Or.inl ?_, ?_, ?_⟩⟩,
    ⟨⟨y, μ₀⟩, mem_retainedBonds.2 ⟨Or.inl ?_, ?_, ?_⟩⟩, (univ : Finset ι).toList,
    nodup_toList _, fun μ ↦ mem_toList.2 (mem_univ μ)⟩
  · exact (mem_levelSites_towerIndex_iff hΩ (i := 0) (Nat.zero_le 1) 0).2
      ⟨by rw [hΩ0]; exact mem_univ _, hlayer1 0 h0B⟩
  · rw [hinner0]
    exact notMem_empty _
  · rw [hinner0]
    exact notMem_empty _
  · have h := (mem_levelSites_towerIndex_iff hΩ (i := 1) le_rfl y).2
      ⟨by rw [hΩ0]; exact mem_univ _, hlayer0 y hyB⟩
    rw [towerIndex_self] at h
    exact h
  · intro h
    rw [← towerIndex_self (L := L) (N := N) (k := 1) y] at h
    exact absurd ((mem_levelInnerSites_towerIndex_iff hΩ (i := 1) le_rfl y).1 h).2
      (by rw [hlayer0 y hyB]; omega)
  · intro h
    have h2 : towerIndex L N 1 1 (y + Pi.single μ₀ 1) ∈ levelInnerSites L N 1 Ω 1 := by
      rw [towerIndex_self]
      exact h
    exact absurd ((mem_levelInnerSites_towerIndex_iff hΩ (i := 1) le_rfl _).1 h2).2
      (by rw [hlayer0 _ hy'B]; omega)

end LatticeGauge
