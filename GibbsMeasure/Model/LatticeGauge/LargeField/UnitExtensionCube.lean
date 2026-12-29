/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.UnitExtension
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCube
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalCubeTowerSelection
public import GibbsMeasure.Model.LatticeGauge.TowerLevelBound
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakened
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverShell
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalRestriction
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvatureEstimate
public import GibbsMeasure.Model.LatticeGauge.DomainSequencePatch

/-!
# The unit extension on the local cube tower

T. Bałaban, CMP 102 (1985) 277, §F, (144)–(151): on the cube tower of an observation, the gauge
transform of a regular field that is axial on the cube, cut to `1` off the links meeting `□̃`, lies
in the regularity class of the torus-rooted tower at an enlarged cap.

* `pow_mul_torusDist_towerIndex_le`: blocking `j` times contracts the `ℓ¹` distance by `L^j`;
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [LinearOrder ι] in
/-- **Blocking `j` times contracts distances**: for two sites of the level `m + j`, their sites of
the level `m` satisfy `L^j d(x_m, y_m) ≤ d(x, y) + |ι| (L^j - 1)`. -/
theorem pow_mul_torusDist_towerIndex_le (m : ℕ) :
    ∀ (j : ℕ) (x y : ι → ZMod (towerSize L N (m + j))),
      (L : ℝ) ^ j * torusDist (towerIndex L N (m + j) m x) (towerIndex L N (m + j) m y) ≤
        torusDist x y + Fintype.card ι * ((L : ℝ) ^ j - 1)
  | 0, x, y => by
    rw [pow_zero, one_mul, sub_self, mul_zero]
    exact ((congrArg₂ torusDist (towerIndex_self x) (towerIndex_self y)).trans
      (add_zero _).symm).le
  | j + 1, x, y => by
    have hx := towerIndex_succ_eq_towerIndex_torusBlockIndex (L := L) (N := N) (t := m)
      (i := m + j) (by omega) x
    have hy := towerIndex_succ_eq_towerIndex_torusBlockIndex (L := L) (N := N) (t := m)
      (i := m + j) (by omega) y
    have ih := pow_mul_torusDist_towerIndex_le m j (torusBlockIndex L (towerSize L N (m + j)) x)
      (torusBlockIndex L (towerSize L N (m + j)) y)
    have hb := Abelian.mul_torusDist_torusBlockIndex_le (n := L) (N := towerSize L N (m + j)) x y
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    change (L : ℝ) ^ (j + 1) * torusDist (towerIndex L N (m + j + 1) m x)
      (towerIndex L N (m + j + 1) m y) ≤ _
    rw [hx, hy]
    calc (L : ℝ) ^ (j + 1) * torusDist
          (towerIndex L N (m + j) m (torusBlockIndex L (towerSize L N (m + j)) x))
          (towerIndex L N (m + j) m (torusBlockIndex L (towerSize L N (m + j)) y)) =
        L * ((L : ℝ) ^ j * torusDist
          (towerIndex L N (m + j) m (torusBlockIndex L (towerSize L N (m + j)) x))
          (towerIndex L N (m + j) m (torusBlockIndex L (towerSize L N (m + j)) y))) := by ring
      _ ≤ L * (torusDist (torusBlockIndex L (towerSize L N (m + j)) x)
            (torusBlockIndex L (towerSize L N (m + j)) y) +
          Fintype.card ι * ((L : ℝ) ^ j - 1)) := mul_le_mul_of_nonneg_left ih hL
      _ = L * torusDist (torusBlockIndex L (towerSize L N (m + j)) x)
            (torusBlockIndex L (towerSize L N (m + j)) y) +
          Fintype.card ι * ((L : ℝ) ^ j * L - L) := by ring
      _ ≤ (torusDist x y + Fintype.card ι * ((L : ℝ) - 1)) +
          Fintype.card ι * ((L : ℝ) ^ j * L - L) := add_le_add hb le_rfl
      _ = torusDist x y + Fintype.card ι * ((L : ℝ) ^ (j + 1) - 1) := by ring

omit [NeZero L] in
/-- **The sites near `□_1` lie in `□̃`** (CMP 102b (144), the collar `r_0 - r_1 ≥ A`): a site within
sup distance `2` of a site of `□_1` lies in `□̃`, for collars `A ≥ 3` and `2 r_0 ≤ T`. -/
theorem mem_torusBox_zero_of_torusSupDist_le_of_mem_one {T : ℕ} [NeZero T] (hL : 2 ≤ L)
    {P A q : ℕ} (hA : 3 ≤ A) (hT : 2 * cubeTowerOuterRadius L P A q 0 ≤ T) {c z w : ι → ZMod T}
    (hz : z ∈ torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q 1 : ZMod T))
      (2 * cubeTowerOuterRadius L P A q 1))
    (hw : ZMod.torusSupDist w z ≤ 2) :
    w ∈ torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod T))
      (2 * cubeTowerOuterRadius L P A q 0) := by
  have hzc := torusSupDist_le_of_mem_torusBox hz
  have hwc : ZMod.torusSupDist w c ≤ cubeTowerOuterRadius L P A q 1 + 2 :=
    (ZMod.torusSupDist_triangle w z c).trans (by omega)
  have hr : cubeTowerOuterRadius L P A q 1 + 3 ≤ cubeTowerOuterRadius L P A q 0 := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [cubeTowerOuterRadius_of_lt (by omega : 0 < 1), cubeTowerOuterRadius_zero]
      simp only [pow_zero, mul_one]
      omega
    · have h1 := mul_pow_le_cubeTowerOuterRadius_sub hL P A (n := 0) (q := q) (by omega)
      have h2 := cubeTowerOuterRadius_succ_le hL P A q 0
      simp only [pow_zero, mul_one, zero_add] at h1 h2
      omega
  refine torusBox_sub_subset_of_torusSupDist_le (r := 1)
    (D := cubeTowerOuterRadius L P A q 1 + 2) hwc (by omega) hT ?_
  rw [mem_torusBox_iff_val]
  intro ν
  simp only [Pi.sub_apply, sub_sub_cancel, Nat.cast_one, mul_one]
  rw [ZMod.val_one_eq_one_mod]
  exact (Nat.mod_le 1 T).trans_lt one_lt_two

omit [NeZero L] in
/-- **The descent sum of the cube gauge is at most its first term**: for `L ≥ 2` and `a, b ≥ 0`,
`∑_{m < t ≤ i} (a L^{-2(t - m)} + b (a L^{-2(t - m)})²) ≤ a + b a²`. -/
theorem sum_Icc_div_pow_add_mul_sq_le (hL : 2 ≤ L) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (m i : ℕ) :
    ∑ t ∈ Finset.Icc (m + 1) i, (a / (L : ℝ) ^ (2 * (t - m)) +
      b * (a / (L : ℝ) ^ (2 * (t - m))) ^ 2) ≤ a + b * a ^ 2 := by
  have hL1 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hab : 0 ≤ a + b * a ^ 2 := add_nonneg ha (mul_nonneg hb (sq_nonneg a))
  have hterm (s : ℕ) : a / (L : ℝ) ^ (2 * (s + 1)) + b * (a / (L : ℝ) ^ (2 * (s + 1))) ^ 2 ≤
      (a + b * a ^ 2) * ((1 / 2 : ℝ) ^ s * (1 / 2)) := by
    have hp : (2 : ℝ) ^ (s + 1) ≤ (L : ℝ) ^ (2 * (s + 1)) :=
      (pow_le_pow_left₀ (by norm_num) hL1 _).trans (pow_le_pow_right₀ (by linarith) (by omega))
    have hq : a / (L : ℝ) ^ (2 * (s + 1)) ≤ a * ((1 / 2 : ℝ) ^ s * (1 / 2)) :=
      calc a / (L : ℝ) ^ (2 * (s + 1)) ≤ a / (2 : ℝ) ^ (s + 1) :=
            div_le_div_of_nonneg_left ha (by positivity) hp
        _ = a * ((1 / 2 : ℝ) ^ s * (1 / 2)) := by rw [← pow_succ, one_div_pow, mul_one_div]
    have hq0 : 0 ≤ a / (L : ℝ) ^ (2 * (s + 1)) := by positivity
    have hq1 : a / (L : ℝ) ^ (2 * (s + 1)) ≤ a := div_le_self ha (one_le_pow₀ (by linarith))
    have hsq : (a / (L : ℝ) ^ (2 * (s + 1))) ^ 2 ≤ a ^ 2 * ((1 / 2 : ℝ) ^ s * (1 / 2)) := by
      rw [sq, sq, mul_assoc]
      exact mul_le_mul hq1 hq hq0 ha
    calc _ ≤ a * ((1 / 2 : ℝ) ^ s * (1 / 2)) + b * (a ^ 2 * ((1 / 2 : ℝ) ^ s * (1 / 2))) :=
          add_le_add hq (mul_le_mul_of_nonneg_left hsq hb)
      _ = _ := by ring
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  calc ∑ k ∈ Finset.range (i + 1 - (m + 1)), (a / (L : ℝ) ^ (2 * (m + 1 + k - m)) +
        b * (a / (L : ℝ) ^ (2 * (m + 1 + k - m))) ^ 2)
      ≤ ∑ k ∈ Finset.range (i + 1 - (m + 1)), (a + b * a ^ 2) * ((1 / 2 : ℝ) ^ k * (1 / 2)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [show m + 1 + k - m = k + 1 by omega]
        exact hterm k
    _ = (a + b * a ^ 2) * (∑ k ∈ Finset.range (i + 1 - (m + 1)), (1 / 2 : ℝ) ^ k) * (1 / 2) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ (a + b * a ^ 2) * 2 * (1 / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hab)
          (by norm_num)
    _ = a + b * a ^ 2 := by ring

end LatticeGauge

/-- info:
'LatticeGauge.pow_mul_torusDist_towerIndex_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.pow_mul_torusDist_towerIndex_le

/-- info:
'LatticeGauge.sum_Icc_div_pow_add_mul_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.sum_Icc_div_pow_add_mul_sq_le
