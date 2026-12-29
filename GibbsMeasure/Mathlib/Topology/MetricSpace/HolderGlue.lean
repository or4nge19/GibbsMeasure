/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Gluing Hölder functions across an interface

* `ENNReal.rpow_add_rpow_le_two_rpow_mul_rpow_add`: `a ^ r + b ^ r ≤ 2 ^ (1 - r) * (a + b) ^ r`
  for `0 ≤ r ≤ 1`, the concavity of `t ↦ t ^ r`.
* `HolderOnWith.union_of_between`: if `f` is `r`-Hölder on `A` and on `B`, `r ≤ 1`, with constants
  `C_A`, `C_B`, and every pair `x ∈ A \ B`, `y ∈ B \ A` has a point `z ∈ A ∩ B` between them
  (`edist x z + edist z y = edist x y`), then `f` is `r`-Hölder on `A ∪ B` with constant
  `2 ^ (1 - r) * max C_A C_B`.
* `holderOnWith_union_sharp`: the factor `2 ^ (1 - r)` is sharp. On `{-1, 0, 1} ⊆ ℝ` the identity
  has constant `1` on `{-1, 0}` and on `{0, 1}`, which meet at the point `0` between them, and no
  constant below `2 ^ (1 - r)` on the union. Matching values on the interface does not give the
  maximum of the two constants.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace ENNReal

/-- **Concavity of `t ↦ t ^ r`** for `0 ≤ r ≤ 1`: `a ^ r + b ^ r ≤ 2 ^ (1 - r) * (a + b) ^ r`. -/
theorem rpow_add_rpow_le_two_rpow_mul_rpow_add (a b : ℝ≥0∞) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) : a ^ r + b ^ r ≤ 2 ^ (1 - r) * (a + b) ^ r := by
  rcases hr₀.eq_or_lt with rfl | hr
  · simp [one_add_one_eq_two]
  have hp : 1 ≤ 1 / r := by rwa [le_div_iff₀ hr, one_mul]
  have hinv (c : ℝ≥0∞) : (c ^ r) ^ (1 / r) = c := by
    rw [← rpow_mul, mul_one_div_cancel hr.ne', rpow_one]
  have h := rpow_add_le_mul_rpow_add_rpow (a ^ r) (b ^ r) hp
  rw [hinv, hinv] at h
  have h' := rpow_le_rpow h hr.le
  rwa [← rpow_mul, one_div_mul_cancel hr.ne', rpow_one, mul_rpow_of_nonneg _ _ hr.le,
    ← rpow_mul, sub_mul, one_div_mul_cancel hr.ne', one_mul] at h'

end ENNReal

variable {X Y : Type*}

section EMetric

variable [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- **Hölder gluing across an interface**: if `f` is `r`-Hölder on `A` and on `B`, `r ≤ 1`, and
every pair `x ∈ A \ B`, `y ∈ B \ A` has a point of `A ∩ B` between them, then `f` is `r`-Hölder on
`A ∪ B` with constant `2 ^ (1 - r) * max C_A C_B`. The factor is sharp
(`holderOnWith_union_sharp`). -/
theorem HolderOnWith.union_of_between {CA CB r : ℝ≥0} {f : X → Y} {A B : Set X} (hr : r ≤ 1)
    (hA : HolderOnWith CA r f A) (hB : HolderOnWith CB r f B)
    (hmid : ∀ x ∈ A \ B, ∀ y ∈ B \ A, ∃ z ∈ A ∩ B, edist x z + edist z y = edist x y) :
    HolderOnWith (2 ^ (1 - (r : ℝ)) * max CA CB) r f (A ∪ B) := by
  have hr' : (0 : ℝ) ≤ 1 - r := sub_nonneg.2 (by exact_mod_cast hr)
  have hcoe : (((2 : ℝ≥0) ^ (1 - (r : ℝ)) * max CA CB : ℝ≥0) : ℝ≥0∞) =
      2 ^ (1 - (r : ℝ)) * (max CA CB : ℝ≥0) := by
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_ne_zero two_ne_zero, ENNReal.coe_ofNat]
  have hone : (1 : ℝ≥0∞) ≤ 2 ^ (1 - (r : ℝ)) := by
    simpa using ENNReal.rpow_le_rpow_of_exponent_le (x := 2) one_le_two hr'
  have hmono {C : ℝ≥0} (hC : C ≤ max CA CB) {x y : X}
      (h : edist (f x) (f y) ≤ C * edist x y ^ (r : ℝ)) :
      edist (f x) (f y) ≤ (((2 : ℝ≥0) ^ (1 - (r : ℝ)) * max CA CB : ℝ≥0) : ℝ≥0∞) *
        edist x y ^ (r : ℝ) := by
    refine h.trans ?_
    rw [hcoe]
    gcongr
    calc (C : ℝ≥0∞) ≤ (max CA CB : ℝ≥0) := by exact_mod_cast hC
      _ = 1 * (max CA CB : ℝ≥0) := (one_mul _).symm
      _ ≤ 2 ^ (1 - (r : ℝ)) * (max CA CB : ℝ≥0) := by gcongr
  have hmix {x y : X} (hx : x ∈ A \ B) (hy : y ∈ B \ A) :
      edist (f x) (f y) ≤ (((2 : ℝ≥0) ^ (1 - (r : ℝ)) * max CA CB : ℝ≥0) : ℝ≥0∞) *
        edist x y ^ (r : ℝ) := by
    obtain ⟨z, hz, hxzy⟩ := hmid x hx y hy
    have hCA : (CA : ℝ≥0∞) ≤ (max CA CB : ℝ≥0) := by exact_mod_cast le_max_left CA CB
    have hCB : (CB : ℝ≥0∞) ≤ (max CA CB : ℝ≥0) := by exact_mod_cast le_max_right CA CB
    calc edist (f x) (f y) ≤ edist (f x) (f z) + edist (f z) (f y) := edist_triangle _ _ _
      _ ≤ CA * edist x z ^ (r : ℝ) + CB * edist z y ^ (r : ℝ) :=
          add_le_add (hA x hx.1 z hz.1) (hB z hz.2 y hy.1)
      _ ≤ (max CA CB : ℝ≥0) * (edist x z ^ (r : ℝ) + edist z y ^ (r : ℝ)) := by
          rw [mul_add]; gcongr
      _ ≤ (max CA CB : ℝ≥0) * (2 ^ (1 - (r : ℝ)) * (edist x z + edist z y) ^ (r : ℝ)) := by
          gcongr
          exact ENNReal.rpow_add_rpow_le_two_rpow_mul_rpow_add _ _ r.2 (by exact_mod_cast hr)
      _ = _ := by rw [hxzy, hcoe, ← mul_assoc, mul_comm ((max CA CB : ℝ≥0) : ℝ≥0∞)]
  intro x hx y hy
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · exact hmono (le_max_left _ _) (hA x hxA y hyA)
  · have hyB : y ∈ B := hy.resolve_left hyA
    by_cases hxB : x ∈ B
    · exact hmono (le_max_right _ _) (hB x hxB y hyB)
    · exact hmix ⟨hxA, hxB⟩ ⟨hyB, hyA⟩
  · have hxB : x ∈ B := hx.resolve_left hxA
    by_cases hyB : y ∈ B
    · exact hmono (le_max_right _ _) (hB x hxB y hyB)
    · rw [edist_comm, edist_comm x]
      exact hmix ⟨hyA, hyB⟩ ⟨hxB, hxA⟩
  · exact hmono (le_max_right _ _) (hB x (hx.resolve_left hxA) y (hy.resolve_left hyA))

end EMetric

/-- **The gluing factor `2 ^ (1 - r)` is sharp** (`HolderOnWith.union_of_between`). The identity of
`ℝ` is `r`-Hölder with constant `1` on `{-1, 0}` and on `{0, 1}`, the point `0` lies between the
two sides, and for `C < 2 ^ (1 - r)` the identity is not `r`-Hölder with constant `C` on the
union. -/
theorem holderOnWith_union_sharp {r C : ℝ≥0} (hC : C < 2 ^ (1 - (r : ℝ))) :
    HolderOnWith 1 r (id : ℝ → ℝ) {-1, 0} ∧ HolderOnWith 1 r (id : ℝ → ℝ) {0, 1} ∧
      (∀ x ∈ ({-1, 0} \ {0, 1} : Set ℝ), ∀ y ∈ ({0, 1} \ {-1, 0} : Set ℝ),
        ∃ z ∈ ({-1, 0} ∩ {0, 1} : Set ℝ), edist x z + edist z y = edist x y) ∧
      ¬HolderOnWith C r (id : ℝ → ℝ) ({-1, 0} ∪ {0, 1}) := by
  have hpair {x y : ℝ} (h : x = y ∨ dist x y = 1) :
      edist (id x) (id y) ≤ ((1 : ℝ≥0) : ℝ≥0∞) * edist x y ^ (r : ℝ) := by
    rcases h with rfl | h
    · simp
    have hd : edist x y = 1 := by rw [edist_dist, h, ENNReal.ofReal_one]
    simp [hd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x (rfl | rfl) y (rfl | rfl) <;> exact hpair (by norm_num [Real.dist_eq])
  · rintro x (rfl | rfl) y (rfl | rfl) <;> exact hpair (by norm_num [Real.dist_eq])
  · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hx' hy hy'
    obtain rfl : x = -1 := by tauto
    obtain rfl : y = 1 := by tauto
    refine ⟨0, by simp, ?_⟩
    simp only [edist_dist, Real.dist_eq]
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    norm_num
  · intro h
    have h₂ := h.dist_le (x := -1) (y := 1) (by simp) (by simp)
    simp only [id, Real.dist_eq] at h₂
    norm_num at h₂
    have hC' : (C : ℝ) < 2 ^ (1 - (r : ℝ)) := by exact_mod_cast hC
    have : (C : ℝ) * 2 ^ (r : ℝ) < 2 := by
      calc (C : ℝ) * 2 ^ (r : ℝ) < 2 ^ (1 - (r : ℝ)) * 2 ^ (r : ℝ) := by gcongr
        _ = 2 := by rw [← Real.rpow_add two_pos, sub_add_cancel, Real.rpow_one]
    linarith
