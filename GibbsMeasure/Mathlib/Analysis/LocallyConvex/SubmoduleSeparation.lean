/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Normalized separation of a submodule from an open convex set
-/

@[expose] public section

/-- A linear functional bounded below on a submodule vanishes there. -/
theorem Submodule.disjoint_iff_exists_dual_of_isOpen {E : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (p : Submodule ℝ E) {s : Set E} (hc : Convex ℝ s) (ho : IsOpen s) {x : E} (hx : x ∈ s) :
    Disjoint (p : Set E) s ↔
      ∃ f : StrongDual ℝ E, f x = -1 ∧ (∀ v ∈ p, f v = 0) ∧ ∀ y ∈ s, f y < 0 := by
  constructor
  · intro h
    obtain ⟨f, t, hs, hp⟩ := geometric_hahn_banach_open hc ho p.convex h.symm
    have ht := (hp 0 p.zero_mem).trans_eq (map_zero f)
    have hfx := (hs x hx).trans_le ht
    refine ⟨(-f x)⁻¹ • f, ?_, ?_, ?_⟩
    · change (-f x)⁻¹ * f x = -1
      rw [inv_neg, neg_mul, inv_mul_cancel₀ hfx.ne]
    · intro v hv
      have hv' : f v = 0 := by
        by_contra hn
        have hle := hp _ (p.smul_mem ((t - 1) / f v) hv)
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hle
        exact (sub_lt_self t zero_lt_one).not_ge hle
      change (-f x)⁻¹ * f v = 0
      rw [hv', mul_zero]
    · intro y hy
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (neg_pos.mpr hfx)) ((hs y hy).trans_le ht)
  · rintro ⟨f, -, hp, hs⟩
    exact Set.disjoint_left.mpr fun v hv hv' ↦ (hs v hv').ne (hp v hv)
