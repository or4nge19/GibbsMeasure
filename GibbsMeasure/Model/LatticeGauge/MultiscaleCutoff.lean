/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreen

/-!
# The layer cutoffs of a multiscale geometry

On the torus `(ℤ/n)^ι` with nested domains `Ω 1 ⊇ ⋯ ⊇ Ω k` separated by `ϱ L^j`
(`∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ L^j < dist x y`), this file builds the partition of unity of the
layers used by the slice of the multiscale `1`-form coercivity (T. Bałaban, CMP 99 (1985), 389,
Thm 3.3; CMP 96 (1984), 223, Sect. C):

* **the cutoff of a set** (`domainCutoff F a t`): `1` within graph distance `a` of `F`, `0` beyond
  `a + t`, linear in the distance `infTorusDist F` in between; `1/t`-Lipschitz along the bonds
  (`abs_domainCutoff_add_single_sub_le`);
* **the layer cutoffs** (`layerCutoff`): `Θ_0 = 1`, `Θ_j` the cutoff of `Ω j` with
  `a_j = 4 d L^{j-1}`, `t_j = L^{j-1}` for `1 ≤ j ≤ k`, `Θ_j = 0` beyond; they decrease in `j`
  (`layerCutoff_succ_le`) if `4 d + 2 ≤ ϱ`;
* **the layer bumps** `θ_j = Θ_j - Θ_{j+1}` (`layerBump`): nonnegative, summing to `1`
  (`sum_layerBump`), supported where the layer is at most `j` (`layer_le_of_layerBump_ne_zero`),
  within `(4 d + 1) L^{j-1}` of `Ω j` and farther than `4 d L^j` from `Ω (j + 1)`
  (`exists_dist_lt_of_layerBump_ne_zero`, `lt_dist_of_layerBump_ne_zero`), and moving by at most
  `2 / ℓ(x)` in total along a bond (`sum_abs_layerBump_add_single_sub_le`): the cutoff `Θ_j` moves
  only at the sites of layer `j - 1`, by at most `L^{-(j-1)}`.
-/

@[expose] public section

open Finset SimpleGraph

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### The distance to a set -/

section Dist

omit [Fintype ι] [NeZero n] in
/-- **A bond has graph length at most `1`.** -/
theorem dist_add_single_le_one (x : ι → ZMod n) (μ : ι) :
    (𝕋 : SimpleGraph (ι → ZMod n)).dist x (x + Pi.single μ 1) ≤ 1 := by
  by_cases hx : x = x + Pi.single μ 1
  · rw [← hx, SimpleGraph.dist_self]; exact zero_le_one
  · have hadj : (𝕋 : SimpleGraph (ι → ZMod n)).Adj x (x + Pi.single μ 1) :=
      (addCayley_adj_iff_neg_add_mem _).2 ⟨Ne.symm hx, Or.inl ⟨μ, by simp⟩⟩
    exact (dist_eq_one_iff_adj.2 hadj).le

/-- **The graph distance from the nearest site of a nonempty set** `F`. -/
noncomputable def infTorusDist (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (x : ι → ZMod n) :
    ℝ :=
  F.inf' hF fun z ↦ ((𝕋 : SimpleGraph (ι → ZMod n)).dist z x : ℝ)

omit [Fintype ι] [NeZero n] in
theorem infTorusDist_le {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {z : ι → ZMod n}
    (hz : z ∈ F) (x : ι → ZMod n) :
    infTorusDist F hF x ≤ ((𝕋 : SimpleGraph (ι → ZMod n)).dist z x : ℝ) :=
  inf'_le _ hz

omit [Fintype ι] [NeZero n] in
theorem exists_infTorusDist_eq {F : Finset (ι → ZMod n)} (hF : F.Nonempty) (x : ι → ZMod n) :
    ∃ z ∈ F, infTorusDist F hF x = ((𝕋 : SimpleGraph (ι → ZMod n)).dist z x : ℝ) :=
  exists_mem_eq_inf' hF _

omit [Fintype ι] [NeZero n] in
theorem infTorusDist_nonneg {F : Finset (ι → ZMod n)} (hF : F.Nonempty) (x : ι → ZMod n) :
    0 ≤ infTorusDist F hF x :=
  le_inf' hF _ fun _ _ ↦ Nat.cast_nonneg _

omit [Fintype ι] [NeZero n] in
theorem infTorusDist_eq_zero {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {x : ι → ZMod n}
    (hx : x ∈ F) : infTorusDist F hF x = 0 :=
  le_antisymm ((infTorusDist_le hF hx x).trans_eq (by rw [SimpleGraph.dist_self, Nat.cast_zero]))
    (infTorusDist_nonneg hF x)

omit [NeZero n] in
/-- **The distance to a set moves by at most `1` along a bond.** -/
theorem abs_infTorusDist_add_single_sub_le {F : Finset (ι → ZMod n)} (hF : F.Nonempty)
    (x : ι → ZMod n) (μ : ι) :
    |infTorusDist F hF (x + Pi.single μ 1) - infTorusDist F hF x| ≤ 1 := by
  have hG := torus_connected (ι := ι) (n := n)
  have h1 := dist_add_single_le_one (n := n) x μ
  have hc : ((𝕋 : SimpleGraph (ι → ZMod n)).dist (x + Pi.single μ 1) x : ℝ) ≤ 1 := by
    rw [SimpleGraph.dist_comm]; exact_mod_cast h1
  have hc' : ((𝕋 : SimpleGraph (ι → ZMod n)).dist x (x + Pi.single μ 1) : ℝ) ≤ 1 := by
    exact_mod_cast h1
  rw [abs_le]
  constructor
  · obtain ⟨z, hz, hzx⟩ := exists_infTorusDist_eq hF (x + Pi.single μ 1)
    have htri : ((𝕋 : SimpleGraph (ι → ZMod n)).dist z x : ℝ) ≤
        (𝕋 : SimpleGraph (ι → ZMod n)).dist z (x + Pi.single μ 1) +
          (𝕋 : SimpleGraph (ι → ZMod n)).dist (x + Pi.single μ 1) x := by
      exact_mod_cast hG.dist_triangle
    have := infTorusDist_le hF hz x
    linarith
  · obtain ⟨z, hz, hzx⟩ := exists_infTorusDist_eq hF x
    have htri : ((𝕋 : SimpleGraph (ι → ZMod n)).dist z (x + Pi.single μ 1) : ℝ) ≤
        (𝕋 : SimpleGraph (ι → ZMod n)).dist z x +
          (𝕋 : SimpleGraph (ι → ZMod n)).dist x (x + Pi.single μ 1) := by
      exact_mod_cast hG.dist_triangle
    have := infTorusDist_le hF hz (x + Pi.single μ 1)
    linarith

end Dist

/-! ### The cutoff of a set -/

section Cutoff

/-- **The cutoff of a set** `F` at distance `a` with ramp `t`: `1` within graph distance `a` of
`F`, `0` beyond `a + t`, and `1 - (dist(x, F) - a) / t` in between; `0` if `F` is empty. -/
noncomputable def domainCutoff (F : Finset (ι → ZMod n)) (a t : ℝ) (x : ι → ZMod n) : ℝ :=
  if hF : F.Nonempty then max 0 (min 1 (1 - (infTorusDist F hF x - a) / t)) else 0

omit [Fintype ι] [NeZero n] in
theorem domainCutoff_nonneg (F : Finset (ι → ZMod n)) (a t : ℝ) (x : ι → ZMod n) :
    0 ≤ domainCutoff F a t x := by
  unfold domainCutoff
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

omit [Fintype ι] [NeZero n] in
theorem domainCutoff_le_one (F : Finset (ι → ZMod n)) (a t : ℝ) (x : ι → ZMod n) :
    domainCutoff F a t x ≤ 1 := by
  unfold domainCutoff
  split_ifs
  · exact max_le zero_le_one (min_le_left _ _)
  · exact zero_le_one

omit [Fintype ι] [NeZero n] in
/-- **The cutoff is `1` on the set** (for `0 ≤ a`, `0 < t`). -/
theorem domainCutoff_eq_one {F : Finset (ι → ZMod n)} {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    {x : ι → ZMod n} (hx : x ∈ F) : domainCutoff F a t x = 1 := by
  have hF : F.Nonempty := ⟨x, hx⟩
  rw [domainCutoff, dite_eq_left hF, infTorusDist_eq_zero hF hx]
  have : 1 ≤ 1 - (0 - a) / t := by
    have : 0 ≤ a / t := div_nonneg ha ht.le
    rw [zero_sub, neg_div]; linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

omit [Fintype ι] [NeZero n] in
/-- **Where the cutoff is positive, the set is closer than `a + t`.** -/
theorem exists_dist_lt_of_domainCutoff_pos {F : Finset (ι → ZMod n)} {a t : ℝ} (ht : 0 < t)
    {x : ι → ZMod n} (h : 0 < domainCutoff F a t x) :
    ∃ z ∈ F, ((𝕋 : SimpleGraph (ι → ZMod n)).dist z x : ℝ) < a + t := by
  unfold domainCutoff at h
  split_ifs at h with hF
  · obtain ⟨z, hz, hzx⟩ := exists_infTorusDist_eq hF x
    refine ⟨z, hz, ?_⟩
    rw [← hzx]
    have h1 : 0 < min 1 (1 - (infTorusDist F hF x - a) / t) := by
      rcases le_or_gt (min 1 (1 - (infTorusDist F hF x - a) / t)) 0 with h0 | h0
      · rw [max_eq_left h0] at h; exact absurd h (lt_irrefl 0)
      · exact h0
    have h2 : 0 < 1 - (infTorusDist F hF x - a) / t := lt_of_lt_of_le h1 (min_le_right _ _)
    have h3 : (infTorusDist F hF x - a) / t < 1 := by linarith
    rw [div_lt_one ht] at h3
    linarith
  · exact absurd h (lt_irrefl 0)

omit [Fintype ι] [NeZero n] in
/-- **Where the cutoff is less than `1`, the set is farther than `a`.** -/
theorem lt_dist_of_domainCutoff_lt_one {F : Finset (ι → ZMod n)} {a t : ℝ} (ht : 0 < t)
    {x : ι → ZMod n} (h : domainCutoff F a t x < 1) :
    ∀ z ∈ F, a < ((𝕋 : SimpleGraph (ι → ZMod n)).dist z x : ℝ) := by
  intro z hz
  have hF : F.Nonempty := ⟨z, hz⟩
  rw [domainCutoff, dite_eq_left hF] at h
  have h1 : min 1 (1 - (infTorusDist F hF x - a) / t) < 1 := by
    rcases le_or_gt (min 1 (1 - (infTorusDist F hF x - a) / t)) 0 with h0 | h0
    · linarith
    · rwa [max_eq_right h0.le] at h
  have h2 : 1 - (infTorusDist F hF x - a) / t < 1 := by
    rcases min_lt_iff.1 h1 with h3 | h3
    · exact absurd h3 (lt_irrefl 1)
    · exact h3
  have h3 : 0 < (infTorusDist F hF x - a) / t := by linarith
  rw [div_pos_iff_of_pos_right ht] at h3
  have := infTorusDist_le hF hz x
  linarith

omit [NeZero n] in
/-- **The cutoff is `1/t`-Lipschitz along the bonds.** -/
theorem abs_domainCutoff_add_single_sub_le (F : Finset (ι → ZMod n)) (a : ℝ) {t : ℝ}
    (ht : 0 < t) (x : ι → ZMod n) (μ : ι) :
    |domainCutoff F a t (x + Pi.single μ 1) - domainCutoff F a t x| ≤ 1 / t := by
  unfold domainCutoff
  split_ifs with hF
  · refine (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
    have h := abs_infTorusDist_add_single_sub_le hF x μ
    have e : 1 - (infTorusDist F hF (x + Pi.single μ 1) - a) / t -
        (1 - (infTorusDist F hF x - a) / t) =
        -((infTorusDist F hF (x + Pi.single μ 1) - infTorusDist F hF x) / t) := by
      field_simp; ring
    rw [e, abs_neg, abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_right h ht.le
  · rw [sub_self, abs_zero]; positivity

omit [NeZero n] in
/-- **The cutoff moves only at distance between `a - 1` and `a + t + 1` from the set.** -/
theorem dist_of_domainCutoff_add_single_ne (F : Finset (ι → ZMod n)) {a t : ℝ} (ht : 0 < t)
    {x : ι → ZMod n} {μ : ι}
    (h : domainCutoff F a t (x + Pi.single μ 1) ≠ domainCutoff F a t x) :
    (∃ z ∈ F, ((𝕋 : SimpleGraph (ι → ZMod n)).dist z x : ℝ) < a + t + 1) ∧
      ∀ z ∈ F, a - 1 < ((𝕋 : SimpleGraph (ι → ZMod n)).dist z x : ℝ) := by
  by_cases hF : F.Nonempty
  · have hL := abs_infTorusDist_add_single_sub_le hF x μ
    rw [abs_le] at hL
    have hval : ∀ y, domainCutoff F a t y = max 0 (min 1 (1 - (infTorusDist F hF y - a) / t)) :=
      fun y ↦ by rw [domainCutoff, dite_eq_left hF]
    rw [hval, hval] at h
    constructor
    · obtain ⟨z, hz, hzx⟩ := exists_infTorusDist_eq hF x
      refine ⟨z, hz, ?_⟩
      rw [← hzx]
      by_contra hc
      push Not at hc
      have h0 : ∀ y, a + t ≤ infTorusDist F hF y →
          max 0 (min 1 (1 - (infTorusDist F hF y - a) / t)) = 0 := fun y hy ↦ by
        have : 1 - (infTorusDist F hF y - a) / t ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ ht]; linarith
        exact max_eq_left ((min_le_right _ _).trans this)
      exact h (by rw [h0 _ (by linarith), h0 _ (by linarith)])
    · intro z hz
      by_contra hc
      push Not at hc
      have hx := infTorusDist_le hF hz x
      have h1 : ∀ y, infTorusDist F hF y ≤ a →
          max 0 (min 1 (1 - (infTorusDist F hF y - a) / t)) = 1 := fun y hy ↦ by
        have : 1 ≤ 1 - (infTorusDist F hF y - a) / t := by
          have : (infTorusDist F hF y - a) / t ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le
          linarith
        rw [min_eq_left this, max_eq_right zero_le_one]
      exact h (by rw [h1 _ (by linarith), h1 _ (by linarith)])
  · exact absurd (by rw [domainCutoff, dite_eq_right hF, domainCutoff, dite_eq_right hF]) h

end Cutoff

/-! ### The layer cutoffs -/

section Layer

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

variable (L k Ω) in
/-- **The layer cutoffs**: `Θ_0 = 1`; for `1 ≤ j ≤ k`, `Θ_j` is the cutoff of `Ω j` at distance
`4 d L^{j-1}` with ramp `L^{j-1}`; `Θ_j = 0` for `j > k`. -/
noncomputable def layerCutoff (j : ℕ) (x : ι → ZMod n) : ℝ :=
  if j = 0 then 1 else if k < j then 0 else
    domainCutoff (Ω j) (4 * Fintype.card ι * (L : ℝ) ^ (j - 1)) ((L : ℝ) ^ (j - 1)) x

variable (L k Ω) in
/-- **The layer bumps** `θ_j = Θ_j - Θ_{j+1}`. -/
noncomputable def layerBump (j : ℕ) (x : ι → ZMod n) : ℝ :=
  layerCutoff L k Ω j x - layerCutoff L k Ω (j + 1) x

omit [NeZero n] in
theorem layerCutoff_nonneg (j : ℕ) (x : ι → ZMod n) : 0 ≤ layerCutoff L k Ω j x := by
  unfold layerCutoff
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact domainCutoff_nonneg _ _ _ _

omit [NeZero n] in
theorem layerCutoff_le_one (j : ℕ) (x : ι → ZMod n) : layerCutoff L k Ω j x ≤ 1 := by
  unfold layerCutoff
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact domainCutoff_le_one _ _ _ _

omit [NeZero n] in
theorem layerCutoff_eq_domainCutoff {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (x : ι → ZMod n) :
    layerCutoff L k Ω j x =
      domainCutoff (Ω j) (4 * Fintype.card ι * (L : ℝ) ^ (j - 1)) ((L : ℝ) ^ (j - 1)) x := by
  rw [layerCutoff, ite_eq_right (by omega), ite_eq_right (by omega)]

omit [NeZero n] in
/-- **The layer cutoffs decrease** if `4 d + 2 ≤ ϱ`: where `Θ_{j+1} > 0` the site is within
`(4 d + 1) L^j < ϱ L^j` of `Ω (j + 1)`, hence in `Ω j` by the separation, where `Θ_j = 1`. -/
theorem layerCutoff_succ_le (hL : 1 ≤ L) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * Fintype.card ι + 2 ≤ ϱ) (j : ℕ) (x : ι → ZMod n) :
    layerCutoff L k Ω (j + 1) x ≤ layerCutoff L k Ω j x := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h0 : layerCutoff L k Ω 0 x = 1 := ite_eq_left rfl
    rw [h0]; exact layerCutoff_le_one _ _
  rcases lt_or_ge j k with hjk | hjk
  · rcases (layerCutoff_nonneg (L := L) (k := k) (Ω := Ω) (j + 1) x).eq_or_lt with h0 | h0
    · rw [← h0]; exact layerCutoff_nonneg _ _
    rw [layerCutoff_eq_domainCutoff (by omega) (by omega)] at h0 ⊢
    have ht : (0 : ℝ) < (L : ℝ) ^ (j + 1 - 1) := pow_pos (by linarith) _
    obtain ⟨z, hz, hzx⟩ := exists_dist_lt_of_domainCutoff_pos ht h0
    have hx : x ∈ Ω j := by
      by_contra hx
      have h1 := hsep j hj hjk x hx z hz
      rw [SimpleGraph.dist_comm] at h1
      have hpow : (0 : ℝ) ≤ (L : ℝ) ^ j := by positivity
      simp only [Nat.add_sub_cancel] at hzx
      have : (4 * Fintype.card ι * (L : ℝ) ^ j + (L : ℝ) ^ j) ≤ ϱ * (L : ℝ) ^ j := by
        nlinarith
      linarith
    rw [layerCutoff_eq_domainCutoff hj hjk.le, domainCutoff_eq_one (by positivity)
      (pow_pos (by linarith) _) hx]
    exact domainCutoff_le_one _ _ _ _
  · rw [layerCutoff, ite_eq_right (by omega), ite_eq_left (by omega)]
    exact layerCutoff_nonneg _ _

omit [NeZero n] in
theorem layerBump_nonneg (hL : 1 ≤ L) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * Fintype.card ι + 2 ≤ ϱ) (j : ℕ) (x : ι → ZMod n) : 0 ≤ layerBump L k Ω j x :=
  sub_nonneg.2 (layerCutoff_succ_le hL hsep hϱ j x)

omit [NeZero n] in
/-- **The layer bumps sum to `1`.** -/
theorem sum_layerBump (x : ι → ZMod n) : ∑ j ∈ range (k + 1), layerBump L k Ω j x = 1 := by
  rw [show (∑ j ∈ range (k + 1), layerBump L k Ω j x) =
    ∑ j ∈ range (k + 1), (layerCutoff L k Ω j x - layerCutoff L k Ω (j + 1) x) from rfl,
    sum_range_sub', layerCutoff, ite_eq_left rfl, layerCutoff, ite_eq_right (by omega),
    ite_eq_left (by omega), sub_zero]

omit [NeZero n] in
/-- **Where a layer bump is not `0`, the cutoffs are strictly between.** -/
theorem layerCutoff_pos_and_lt_one_of_layerBump_ne_zero (hL : 1 ≤ L) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * Fintype.card ι + 2 ≤ ϱ) {j : ℕ} {x : ι → ZMod n} (h : layerBump L k Ω j x ≠ 0) :
    0 < layerCutoff L k Ω j x ∧ layerCutoff L k Ω (j + 1) x < 1 := by
  have h1 := layerCutoff_succ_le hL hsep hϱ j x
  have h2 := layerCutoff_nonneg (L := L) (k := k) (Ω := Ω) (j + 1) x
  have h3 := layerCutoff_le_one (L := L) (k := k) (Ω := Ω) j x
  unfold layerBump at h
  constructor
  · by_contra hc
    push Not at hc
    exact h (by linarith)
  · by_contra hc
    push Not at hc
    exact h (by linarith)

omit [NeZero n] in
/-- **Where `θ_j ≠ 0` (`j < k`), `Ω (j + 1)` is farther than `4 d L^j`.** -/
theorem lt_dist_of_layerBump_ne_zero (hL : 1 ≤ L) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * Fintype.card ι + 2 ≤ ϱ) {j : ℕ} {x : ι → ZMod n} (h : layerBump L k Ω j x ≠ 0)
    (hjk : j < k) :
    ∀ z ∈ Ω (j + 1), 4 * Fintype.card ι * (L : ℝ) ^ j <
      ((𝕋 : SimpleGraph (ι → ZMod n)).dist z x : ℝ) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 := (layerCutoff_pos_and_lt_one_of_layerBump_ne_zero hL hsep hϱ h).2
  rw [layerCutoff_eq_domainCutoff (by omega) (by omega)] at h1
  have := lt_dist_of_domainCutoff_lt_one (pow_pos hL' _) h1
  simpa using this

omit [NeZero n] in
/-- **Where `θ_j ≠ 0` (`1 ≤ j`), `Ω j` is within `(4 d + 1) L^{j-1}`.** -/
theorem exists_dist_lt_of_layerBump_ne_zero (hL : 1 ≤ L) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * Fintype.card ι + 2 ≤ ϱ) {j : ℕ} {x : ι → ZMod n} (h : layerBump L k Ω j x ≠ 0)
    (hj : 1 ≤ j) :
    ∃ z ∈ Ω j, ((𝕋 : SimpleGraph (ι → ZMod n)).dist z x : ℝ) <
      (4 * Fintype.card ι + 1) * (L : ℝ) ^ (j - 1) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 := (layerCutoff_pos_and_lt_one_of_layerBump_ne_zero hL hsep hϱ h).1
  have hjk : j ≤ k := by
    by_contra hc
    rw [layerCutoff, ite_eq_right (by omega), ite_eq_left (by omega)] at h1
    exact lt_irrefl 0 h1
  rw [layerCutoff_eq_domainCutoff hj hjk] at h1
  obtain ⟨z, hz, hzx⟩ := exists_dist_lt_of_domainCutoff_pos (pow_pos hL' _) h1
  exact ⟨z, hz, by linarith⟩

omit [NeZero n] in
/-- **Where `θ_j ≠ 0`, the layer is at most `j`.** -/
theorem layer_le_of_layerBump_ne_zero (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * Fintype.card ι + 2 ≤ ϱ) {j : ℕ} {x : ι → ZMod n} (h : layerBump L k Ω j x ≠ 0) :
    layer k Ω x ≤ j := by
  rcases le_or_gt k j with hkj | hjk
  · exact (layer_le k Ω x).trans hkj
  by_contra hc
  push Not at hc
  have hx : x ∈ Ω (j + 1) := mem_of_le_layer hgeom.nested (by omega) hc
  have := lt_dist_of_layerBump_ne_zero hgeom.one_le hsep hϱ h hjk x hx
  rw [SimpleGraph.dist_self, Nat.cast_zero] at this
  have : (0 : ℝ) ≤ 4 * Fintype.card ι * (L : ℝ) ^ j := by positivity
  linarith

omit [NeZero n] in
/-- **The cutoff `Θ_j` moves only at the sites of layer `j - 1`, by at most `L^{-(j-1)}`.** -/
theorem abs_layerCutoff_add_single_sub_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * Fintype.card ι + 2 ≤ ϱ) (j : ℕ) (x : ι → ZMod n) (μ : ι) :
    |layerCutoff L k Ω j (x + Pi.single μ 1) - layerCutoff L k Ω j x| ≤
      if layer k Ω x + 1 = j then (layerScale L k Ω x)⁻¹ else 0 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0 : (0 : ℝ) < L := by linarith
  have hrhs : 0 ≤ if layer k Ω x + 1 = j then (layerScale L k Ω x)⁻¹ else 0 := by
    split_ifs
    · exact inv_nonneg.2 (layerScale_pos hgeom.one_le x).le
    · exact le_rfl
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h0 : ∀ y, layerCutoff L k Ω 0 y = 1 := fun y ↦ ite_eq_left rfl
    rw [h0, h0, sub_self, abs_zero]; exact hrhs
  rcases lt_or_ge k j with hkj | hjk
  · have h0 : ∀ y, layerCutoff L k Ω j y = 0 := fun y ↦ by
      rw [layerCutoff, ite_eq_right (by omega), ite_eq_left hkj]
    rw [h0, h0, sub_self, abs_zero]
    exact hrhs
  rw [layerCutoff_eq_domainCutoff hj hjk, layerCutoff_eq_domainCutoff hj hjk]
  by_cases hΔ : domainCutoff (Ω j) (4 * Fintype.card ι * (L : ℝ) ^ (j - 1)) ((L : ℝ) ^ (j - 1))
      (x + Pi.single μ 1) =
    domainCutoff (Ω j) (4 * Fintype.card ι * (L : ℝ) ^ (j - 1)) ((L : ℝ) ^ (j - 1)) x
  · rw [hΔ, sub_self, abs_zero]; exact hrhs
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨μ⟩
  have hd' : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
  have hpow : (1 : ℝ) ≤ (L : ℝ) ^ (j - 1) := one_le_pow₀ hL'
  obtain ⟨⟨z, hz, hzx⟩, hfar⟩ := dist_of_domainCutoff_add_single_ne (Ω j) (pow_pos hL0 _) hΔ
  have hxj : x ∉ Ω j := by
    intro hx
    have := hfar x hx
    rw [SimpleGraph.dist_self, Nat.cast_zero] at this
    nlinarith
  have hlt : layer k Ω x < j := by
    by_contra hc
    push Not at hc
    exact hxj (mem_of_le_layer hgeom.nested hj hc)
  have hge : j - 1 ≤ layer k Ω x := by
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · omega
    have hxj' : x ∈ Ω (j - 1) := by
      by_contra hc
      have h1 := hsep (j - 1) (by omega) (by omega) x hc z (by rwa [Nat.sub_add_cancel hj])
      rw [SimpleGraph.dist_comm] at h1
      have : (4 * Fintype.card ι * (L : ℝ) ^ (j - 1) + (L : ℝ) ^ (j - 1) + 1) ≤
          ϱ * (L : ℝ) ^ (j - 1) := by nlinarith
      linarith
    exact (mem_iff_le_layer hgeom.nested (by omega) (by omega)).1 hxj'
  have hlay : layer k Ω x + 1 = j := by omega
  rw [ite_eq_left hlay]
  have hsc : layerScale L k Ω x = (L : ℝ) ^ (j - 1) := by
    rw [layerScale, show layer k Ω x = j - 1 by omega]
  rw [hsc, ← one_div]
  exact abs_domainCutoff_add_single_sub_le _ _ (pow_pos hL0 _) x μ

omit [NeZero n] in
/-- **The layer bumps move by at most `2 / ℓ(x)` in total along a bond.** -/
theorem sum_abs_layerBump_add_single_sub_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * Fintype.card ι + 2 ≤ ϱ) (x : ι → ZMod n) (μ : ι) :
    ∑ j ∈ range (k + 1), |layerBump L k Ω j (x + Pi.single μ 1) - layerBump L k Ω j x| ≤
      2 * (layerScale L k Ω x)⁻¹ := by
  set f : ℕ → ℝ := fun j ↦ |layerCutoff L k Ω j (x + Pi.single μ 1) - layerCutoff L k Ω j x|
    with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j ↦ abs_nonneg _
  have hsum : ∑ j ∈ range (k + 2), f j ≤ (layerScale L k Ω x)⁻¹ := by
    calc ∑ j ∈ range (k + 2), f j ≤ ∑ j ∈ range (k + 2),
          (if layer k Ω x + 1 = j then (layerScale L k Ω x)⁻¹ else 0) :=
          sum_le_sum fun j _ ↦ abs_layerCutoff_add_single_sub_le hgeom hsep hϱ j x μ
      _ ≤ (layerScale L k Ω x)⁻¹ := by
          rw [sum_ite_eq]
          split_ifs
          · exact le_rfl
          · exact inv_nonneg.2 (layerScale_pos hgeom.one_le x).le
  have hpt : ∀ j, |layerBump L k Ω j (x + Pi.single μ 1) - layerBump L k Ω j x| ≤
      f j + f (j + 1) := fun j ↦ by
    have e : layerBump L k Ω j (x + Pi.single μ 1) - layerBump L k Ω j x =
        (layerCutoff L k Ω j (x + Pi.single μ 1) - layerCutoff L k Ω j x) -
          (layerCutoff L k Ω (j + 1) (x + Pi.single μ 1) - layerCutoff L k Ω (j + 1) x) := by
      simp only [layerBump]; ring
    rw [e]
    exact abs_sub _ _
  have h1 : ∑ j ∈ range (k + 1), f j ≤ ∑ j ∈ range (k + 2), f j :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun j _ _ ↦ hf0 j
  have h2 : ∑ j ∈ range (k + 1), f (j + 1) ≤ ∑ j ∈ range (k + 2), f j := by
    rw [sum_range_succ' f (k + 1)]
    linarith [hf0 0]
  calc _ ≤ ∑ j ∈ range (k + 1), (f j + f (j + 1)) := sum_le_sum fun j _ ↦ hpt j
    _ = ∑ j ∈ range (k + 1), f j + ∑ j ∈ range (k + 1), f (j + 1) := sum_add_distrib
    _ ≤ _ := by linarith

end Layer

end LatticeGauge.Multiscale
