/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleWindow
public import GibbsMeasure.Model.LatticeGauge.Abelian.MeanScaleDiff

/-!
# The multiscale geometry near a site

Local facts about the multiscale geometry of `LatticeGauge.Multiscale` on the torus `(ℤ/n)^ι`,
for the local comparison of the multiscale operator with the single-layer ones.

* **Distances.** The graph distance of the torus is at most the `ℓ¹` torus distance
  (`dist_le_torusDist`, from a step towards the target, `exists_adj_torusNatDist_succ`); two
  sites of one block of side `L^j` are within `d L^j` (`torusDist_le_of_blockCorner_eq`); the
  `ℓ¹` ball of radius `r ≥ 1` has at most `e 4^d r^d` sites (`card_filter_torusDist_le_pow`).
* **Layers near a site.** Under the separation of the domains, a site within `ℓ¹` distance
  `ϱ L^{m+1}` of a site of layer `m` has layer at most `m + 1`
  (`layer_le_add_one_of_torusDist_le`), and one within `ϱ L^{m-1}` has layer at least `m - 1`
  (`sub_one_le_layer_of_torusDist_le`).
* **The layer distance near a site.** Across a region of layers `≥ m'` the layer distance is at
  most `L^{-m'}` times the `ℓ¹` distance (`layerDist_le_mul_torusDist`), hence within `ℓ¹`
  distance `r` of `x`, `2 r ≤ ϱ L^{m-1}`, it is at most `r L^{-(m-1)}`
  (`layerDist_le_of_torusDist_le`).
-/
@[expose] public section

open Finset Matrix SimpleGraph Function

namespace LatticeGauge.Multiscale

/-! ### The torus distance and the graph distance -/

section Distance

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- The `ℓ¹` torus distance as a natural number. -/
def torusNatDist (x y : ι → ZMod n) : ℕ :=
  ∑ ν, (x ν - y ν).valMinAbs.natAbs

omit [DecidableEq ι] [NeZero n] in
theorem torusDist_eq_torusNatDist (x y : ι → ZMod n) :
    torusDist x y = (torusNatDist x y : ℝ) := by
  simp [torusDist, torusNatDist]

omit [DecidableEq ι] [NeZero n] in
theorem torusNatDist_eq_zero_iff {x y : ι → ZMod n} : torusNatDist x y = 0 ↔ x = y := by
  simp only [torusNatDist, sum_eq_zero_iff, mem_univ, true_implies, Int.natAbs_eq_zero,
    ZMod.valMinAbs_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ funext h, fun h ν ↦ by rw [h]⟩

/-- **One step towards `y`**: if `z ≠ y`, a neighbour `z'` of `z` is one step closer to `y`. -/
theorem exists_adj_torusNatDist_succ {z y : ι → ZMod n} (h : z ≠ y) :
    ∃ z', (𝕋 : SimpleGraph (ι → ZMod n)).Adj z z' ∧ torusNatDist z' y + 1 = torusNatDist z y := by
  obtain ⟨μ, hμ⟩ : ∃ μ, z μ ≠ y μ := by
    by_contra! hc
    exact h (funext hc)
  set v := (z μ - y μ).valMinAbs with hv
  have hv0 : v ≠ 0 := by
    rw [hv, Ne, ZMod.valMinAbs_eq_zero, sub_eq_zero]
    exact hμ
  have hmem := ZMod.valMinAbs_mem_Ioc (z μ - y μ)
  rw [← hv] at hmem
  obtain ⟨hlo, hhi⟩ := hmem
  have hone : (1 : ZMod n) ≠ 0 := by
    intro h1
    apply hμ
    have : ∀ a : ZMod n, a = 0 := fun a ↦ by rw [← mul_one a, h1, mul_zero]
    rw [this (z μ), this (y μ)]
  have hsingle : (Pi.single μ (1 : ZMod n) : ι → ZMod n) ≠ 0 := fun h0 ↦ hone (by
    simpa using congrFun h0 μ)
  -- the coordinate steps by `-sign v`
  set s : ℤ := if 0 < v then -1 else 1 with hs
  have hstep : (z μ + (s : ZMod n) - y μ).valMinAbs = v + s := by
    rw [ZMod.valMinAbs_spec]
    refine ⟨?_, ?_, ?_⟩
    · push_cast
      rw [hv, ZMod.coe_valMinAbs]
      ring
    · simp only [hs]
      split_ifs <;> omega
    · simp only [hs]
      split_ifs <;> omega
  have habs : (v + s).natAbs + 1 = v.natAbs := by
    simp only [hs]
    split_ifs <;> omega
  have hs0 : (s : ZMod n) ≠ 0 := by
    simp only [hs]
    split_ifs
    · simpa using hone
    · simpa using hone
  refine ⟨z + Pi.single μ (s : ZMod n), ?_, ?_⟩
  · refine (addCayley_adj_iff_neg_add_mem _).2 ⟨?_, ?_⟩
    · intro heq
      apply hs0
      have := congrFun heq μ
      simpa using this
    · simp only [neg_add_cancel_left]
      simp only [hs]
      split_ifs
      · right
        refine ⟨μ, ?_⟩
        simp [Pi.single_neg]
      · left
        exact ⟨μ, by simp⟩
  · simp only [torusNatDist]
    rw [← Finset.add_sum_erase _ _ (mem_univ μ), ← Finset.add_sum_erase _ _ (mem_univ μ)]
    have hrest : ∑ ν ∈ univ.erase μ,
        ((z + Pi.single μ (s : ZMod n) : ι → ZMod n) ν - y ν).valMinAbs.natAbs =
        ∑ ν ∈ univ.erase μ, (z ν - y ν).valMinAbs.natAbs :=
      sum_congr rfl fun ν hν ↦ by
        rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hν), add_zero]
    rw [hrest, Pi.add_apply, Pi.single_eq_same, hstep, ← hv]
    omega

/-- **The graph distance is at most the `ℓ¹` torus distance.** -/
theorem dist_le_torusNatDist (x y : ι → ZMod n) :
    (𝕋 : SimpleGraph (ι → ZMod n)).dist x y ≤ torusNatDist x y := by
  induction h : torusNatDist x y using Nat.strong_induction_on generalizing x with
  | _ t ih =>
    by_cases hxy : x = y
    · rw [hxy, SimpleGraph.dist_self]
      exact Nat.zero_le _
    · obtain ⟨z', hadj, hz'⟩ := exists_adj_torusNatDist_succ hxy
      have h1 := ih (torusNatDist z' y) (by omega) z' rfl
      have hconn : (𝕋 : SimpleGraph (ι → ZMod n)).Connected := torus_connected
      calc (𝕋 : SimpleGraph (ι → ZMod n)).dist x y
          ≤ (𝕋 : SimpleGraph (ι → ZMod n)).dist x z' + (𝕋 : SimpleGraph (ι → ZMod n)).dist z' y :=
            hconn.dist_triangle
        _ ≤ 1 + torusNatDist z' y := by
            rw [(SimpleGraph.dist_eq_one_iff_adj).2 hadj]
            omega
        _ = t := by omega

theorem dist_le_torusDist (x y : ι → ZMod n) :
    ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ) ≤ torusDist x y := by
  rw [torusDist_eq_torusNatDist]
  exact_mod_cast dist_le_torusNatDist x y

omit [DecidableEq ι] in
/-- **Two sites of one block of side `L^j` are within `ℓ¹` distance `d L^j`.** -/
theorem torusDist_le_of_blockCorner_eq {L j : ℕ} (hL : 0 < L) {z y : ι → ZMod n}
    (h : blockCorner L j z = blockCorner L j y) :
    torusDist z y ≤ Fintype.card ι * (L : ℝ) ^ j := by
  rw [blockCorner_eq_iff hL] at h
  rw [torusDist]
  have hP : 0 < L ^ j := pow_pos hL j
  calc ∑ ν, ((z ν - y ν).valMinAbs.natAbs : ℝ) ≤ ∑ _ν : ι, ((L ^ j : ℕ) : ℝ) :=
        sum_le_sum fun ν _ ↦ by
          have hq := h ν
          set P := L ^ j
          set a := (z ν).val
          set b := (y ν).val
          have ha := Nat.div_add_mod a P
          have hb := Nat.div_add_mod b P
          have hra := Nat.mod_lt a hP
          have hrb := Nat.mod_lt b hP
          have hcast : (((a : ℤ) - b : ℤ) : ZMod n) = z ν - y ν := by
            push_cast
            simp [a, b, ZMod.natCast_val, ZMod.cast_id]
          have h1 := natAbs_valMinAbs_le_of_intCast_eq hcast
          rw [hq] at ha
          set t := P * (b / P)
          have h2 : ((a : ℤ) - b).natAbs ≤ P := by omega
          exact_mod_cast h1.trans h2
    _ = Fintype.card ι * (L : ℝ) ^ j := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        push_cast
        ring

/-- **The `ℓ¹` balls of radius `r ≥ 1` have at most `e 4^d r^d` sites.** -/
theorem card_filter_torusDist_le_pow (x : ι → ZMod n) {r : ℝ} (hr : 1 ≤ r) :
    (#(univ.filter fun y ↦ torusDist x y ≤ r) : ℝ) ≤
      Real.exp 1 * 4 ^ Fintype.card ι * r ^ Fintype.card ι := by
  have hr0 : 0 < r := by linarith
  have hs : 0 < 1 / r := by positivity
  have hsum : ∑ y, Real.exp (-(1 / r * torusDist x y)) ≤ (4 * r) ^ Fintype.card ι := by
    refine (sum_exp_neg_mul_torusDist_le x hs).trans (pow_le_pow_left₀ ?_ ?_ _)
    · have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hs)
      have : 0 < 1 - Real.exp (-(1 / r)) := by linarith
      positivity
    · refine (Abelian.two_div_one_sub_exp_neg_le hs).trans ?_
      rw [div_le_iff₀ hs]
      have h1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr
      have : 4 * r * (1 / r) = 4 := by field_simp
      rw [this]
      linarith
  calc (#(univ.filter fun y ↦ torusDist x y ≤ r) : ℝ)
      = ∑ y ∈ univ.filter (fun y ↦ torusDist x y ≤ r), (1 : ℝ) := by simp
    _ ≤ ∑ y ∈ univ.filter (fun y ↦ torusDist x y ≤ r),
          Real.exp 1 * Real.exp (-(1 / r * torusDist x y)) := sum_le_sum fun y hy ↦ by
        rw [mem_filter] at hy
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have : 1 / r * torusDist x y ≤ 1 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_one hr0]
          exact hy.2
        linarith
    _ ≤ ∑ y, Real.exp 1 * Real.exp (-(1 / r * torusDist x y)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = Real.exp 1 * ∑ y, Real.exp (-(1 / r * torusDist x y)) := by rw [mul_sum]
    _ ≤ Real.exp 1 * (4 * r) ^ Fintype.card ι :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos 1).le
    _ = _ := by rw [mul_pow]; ring

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The layer distance across a region of coarse layers**: if every site at least as close to
`y` as `z` (in `ℓ¹`) has layer `≥ m`, then `d(z, y) ≤ L^{-m} |z - y|₁`. -/
theorem layerDist_le_mul_torusDist (hL : 1 ≤ L) {m : ℕ} {z y : ι → ZMod n}
    (hball : ∀ w, torusNatDist w y ≤ torusNatDist z y → m ≤ layer k Ω w) :
    layerDist 𝕋 (L : ℝ) k Ω z y ≤ torusDist z y * (L : ℝ)⁻¹ ^ m := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLi0 : (0 : ℝ) ≤ (L : ℝ)⁻¹ := inv_nonneg.2 hL0.le
  have hLi1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hL)
  have hc : ∀ u v, 0 ≤ layerCost (L : ℝ) k Ω u v := fun u v ↦ layerCost_nonneg' u v
  rw [torusDist_eq_torusNatDist]
  induction h : torusNatDist z y using Nat.strong_induction_on generalizing z with
  | _ t ih =>
    by_cases hzy : z = y
    · subst hzy
      rw [layerDist, weightedDist_self hc]
      positivity
    · obtain ⟨z', hadj, hz'⟩ := exists_adj_torusNatDist_succ hzy
      have hball' : ∀ w, torusNatDist w y ≤ torusNatDist z' y → m ≤ layer k Ω w :=
        fun w hw ↦ hball w (by omega)
      have h1 := ih (torusNatDist z' y) (by omega) hball' rfl
      have hconn : (𝕋 : SimpleGraph (ι → ZMod n)).Connected := torus_connected
      have hcost : layerCost (L : ℝ) k Ω z z' ≤ (L : ℝ)⁻¹ ^ m := by
        have hz := hball z (by omega)
        have hz'm := hball z' (by omega)
        exact pow_le_pow_of_le_one hLi0 hLi1 (le_max_of_le_left hz)
      calc layerDist 𝕋 (L : ℝ) k Ω z y
          ≤ layerDist 𝕋 (L : ℝ) k Ω z z' + layerDist 𝕋 (L : ℝ) k Ω z' y :=
            layerDist_triangle hconn hL0.le z z' y
        _ ≤ (L : ℝ)⁻¹ ^ m + (torusNatDist z' y : ℝ) * (L : ℝ)⁻¹ ^ m :=
            add_le_add ((weightedDist_le_of_adj hc hadj).trans hcost) h1
        _ = (t : ℝ) * (L : ℝ)⁻¹ ^ m := by
            have : (t : ℝ) = torusNatDist z' y + 1 := by exact_mod_cast (by omega : t = _)
            rw [this]
            ring

variable {ϱ : ℝ}

/-- **No site within `ℓ¹` distance `ϱ L^{m+1}` of a site of layer `m` is two layers coarser.** -/
theorem layer_le_add_one_of_torusDist_le (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {x w : ι → ZMod n} (hxw : torusDist x w ≤ ϱ * (L : ℝ) ^ (layer k Ω x + 1)) :
    layer k Ω w ≤ layer k Ω x + 1 := by
  by_contra hlt
  push Not at hlt
  set m := layer k Ω x
  have hwk := layer_le k Ω w
  have hw : w ∈ Ω (m + 2) := mem_of_le_layer hΩ (by omega) (by omega)
  have hx : x ∉ Ω (m + 1) := not_mem_of_layer_lt (k := k) (by omega) (by omega)
  have h := hsep (m + 1) (by omega) (by omega) x hx w hw
  have h2 := (dist_le_torusDist x w)
  linarith

/-- **No site within `ℓ¹` distance `ϱ L^{m-1}` of a site of layer `m` is two layers finer.** -/
theorem sub_one_le_layer_of_torusDist_le (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {x w : ι → ZMod n} (hxw : torusDist x w ≤ ϱ * (L : ℝ) ^ (layer k Ω x - 1)) :
    layer k Ω x - 1 ≤ layer k Ω w := by
  set m := layer k Ω x
  by_cases hm : m ≤ 1
  · omega
  push Not at hm
  have hmk := layer_le k Ω x
  have hx : x ∈ Ω (m - 1 + 1) := by
    rw [Nat.sub_add_cancel (by omega)]
    exact mem_of_le_layer hΩ (by omega) le_rfl
  by_contra hlt
  push Not at hlt
  have hw : w ∉ Ω (m - 1) := not_mem_of_layer_lt hlt (by omega)
  have h := hsep (m - 1) (by omega) (by omega) w hw x hx
  have h2 := dist_le_torusDist w x
  rw [torusDist_comm] at h2
  linarith

/-- **The layer distance near a site**: within `ℓ¹` distance `r` of `x`, if `2 r ≤ ϱ L^{m-1}`,
`m = j(x)`, the layer distance is at most `r L^{-(m-1)}`. -/
theorem layerDist_le_of_torusDist_le (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {x y : ι → ZMod n} {r : ℝ} (hxy : torusDist x y ≤ r)
    (hr : 2 * r ≤ ϱ * (L : ℝ) ^ (layer k Ω x - 1)) :
    layerDist 𝕋 (L : ℝ) k Ω x y ≤ r * (L : ℝ)⁻¹ ^ (layer k Ω x - 1) := by
  have hLi : (0 : ℝ) ≤ (L : ℝ)⁻¹ ^ (layer k Ω x - 1) := by positivity
  refine (layerDist_le_mul_torusDist hL fun w hw ↦ ?_).trans
    (mul_le_mul_of_nonneg_right hxy hLi)
  refine sub_one_le_layer_of_torusDist_le hΩ hsep ?_
  have h1 := torusDist_triangle x y w
  rw [torusDist_comm y w, torusDist_eq_torusNatDist w y, torusDist_eq_torusNatDist x y] at h1
  have h2 : (torusNatDist w y : ℝ) ≤ torusNatDist x y := by exact_mod_cast hw
  rw [torusDist_eq_torusNatDist] at hxy
  linarith

end Distance

end LatticeGauge.Multiscale
