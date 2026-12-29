/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexLocality
public import GibbsMeasure.Model.LatticeGauge.TowerLevelField

/-!
# The read region of the continued source chart lies in an axial ball

T. Bałaban, CMP 99 (1985), 389, (1.23) and the remark after (1.26) ("the result is local");
CMP 98 (1985), 17, proof of Proposition 1 (the axial gauge from a site): the continued source
chart `towerNewCoordC` on a link `c` of level `i ≤ K` reads only the fine links of the two end
blocks of `c` (`towerNewCoordC_apply_congr_of_towerIndex`, `towerBlockPairLinks`). Both end points
of every such link lie within `ℓ¹` distance `(d + 1) L^{K-i} - d ≤ 2 d L^{K-i}` of every fine site
`y` of the block of `c₋`, so the axial gauge from `y` (`baseAxial`, `axialCutoffLog`) at the radius
`2 d L^{K-i}` covers the read region.

* `torusDist_le_of_towerIndex_eq_or`: a fine site of the two end blocks of `c` is within
  `(d + 1) L^{K-i} - d` of a fine site of the block of `c₋`
  (`torusDist_le_pow_mul_torusDist_towerIndex`).
* `torusDist_le_of_mem_towerBlockPairLinks`: both end points of a read link are within
  `(d + 1) L^{K-i} - d`; `torusDist_le_two_mul_of_mem_towerBlockPairLinks`: within the axial
  radius `2 d L^{K-i}` (a natural number, the radius of `axialCutoffLog`).
* `exists_towerIndex_eq` (`TowerLevelField`) is the witness: every block has a fine site.
-/

@[expose] public section

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **A fine site of the two end blocks of a link `c` of level `i` is within
`(d + 1) L^{K-i} - d` of every fine site of the block of `c₋`** (`ℓ¹` distance `torusDist`). -/
theorem torusDist_le_of_towerIndex_eq_or {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) {x y : ι → ZMod (towerSize L N K)}
    (hy : towerIndex L N K i y = c.site)
    (hx : towerIndex L N K i x = c.site ∨ towerIndex L N K i x = c.target (Pi.single · 1)) :
    torusDist x y ≤ (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) - Fintype.card ι := by
  have h := torusDist_le_pow_mul_torusDist_towerIndex (L := L) (N := N) hi x y
  have h1 : torusDist (towerIndex L N K i x) (towerIndex L N K i y) ≤ 1 := by
    rw [hy]
    rcases hx with hx | hx
    · rw [hx, torusDist_self]
      exact zero_le_one
    · rw [hx, torusDist_comm]
      exact torusDist_add_single_le c.site c.dir
  have hL : (0 : ℝ) ≤ (L : ℝ) ^ (K - i) := by positivity
  have h2 := mul_le_of_le_one_right hL h1
  linarith

/-- **Both end points of every link read by the chart on `c` are within `(d + 1) L^{K-i} - d` of
every fine site `y` of the block of `c₋`** (`towerBlockPairLinks`, the read region of
`towerNewCoordC_apply_congr_of_towerIndex`). -/
theorem torusDist_le_of_mem_towerBlockPairLinks {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) {y : ι → ZMod (towerSize L N K)}
    (hy : towerIndex L N K i y = c.site) {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : l ∈ towerBlockPairLinks L N c K) :
    torusDist l.site y ≤ (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) - Fintype.card ι ∧
      torusDist (l.target (Pi.single · 1)) y ≤
        (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) - Fintype.card ι :=
  ⟨torusDist_le_of_towerIndex_eq_or hi c hy hl.2.1,
    torusDist_le_of_towerIndex_eq_or hi c hy hl.2.2⟩

/-- **The read region lies in the axial ball of radius `2 d L^{K-i}`** about every fine site `y` of
the block of `c₋`: both end points of every link of `towerBlockPairLinks L N c K` are within
`2 d L^{K-i}` of `y` (the radius of `axialCutoffLog`, a natural number). -/
theorem torusDist_le_two_mul_of_mem_towerBlockPairLinks {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) {y : ι → ZMod (towerSize L N K)}
    (hy : towerIndex L N K i y = c.site) {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : l ∈ towerBlockPairLinks L N c K) :
    torusDist l.site y ≤ ((2 * Fintype.card ι * L ^ (K - i) : ℕ) : ℝ) ∧
      torusDist (l.target (Pi.single · 1)) y ≤ ((2 * Fintype.card ι * L ^ (K - i) : ℕ) : ℝ) := by
  have hd : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨c.dir⟩
  have hP : (1 : ℝ) ≤ (L : ℝ) ^ (K - i) :=
    one_le_pow₀ (by exact_mod_cast NeZero.one_le)
  have hle : (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) - Fintype.card ι ≤
      ((2 * Fintype.card ι * L ^ (K - i) : ℕ) : ℝ) := by
    push_cast
    nlinarith
  obtain ⟨h1, h2⟩ := torusDist_le_of_mem_towerBlockPairLinks hi c hy hl
  exact ⟨h1.trans hle, h2.trans hle⟩

end LatticeGauge
