/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceDimension

/-!
# The tower thresholds lowered by one

The small-field event `towerGood` of the photon tower bounds every basis coordinate of level `j`
by `qⱼ` and the terminal curvature by `t`; it grows with the thresholds (`towerGood_mono`). With
the thresholds `qⱼ = (v + (j + 1) log L / 2)^{p₀}` lowered by one, the Gaussian tails of the basis
coordinates still beat the coordinate count:

* `sum_pow_mul_exp_towerThreshold_sub_one_le`: for `v ≥ 3`, `p₀ v^{p₀-1} ≥ 28`, `L ≥ 2`, `d ≤ 6`,
  `∑ᵢ L^{d(i+1)} e^{-(qᵢ - 1)²/2} ≤ e^{-v^{p₀}/2}` (each `qᵢ ≥ 3`, so `(qᵢ - 1)² ≥ qᵢ`);
* `sum_towerBasisIndex_exp_towerThreshold_sub_one_le`: the basis coordinates of all levels give
  `∑_{j, Υ} 2 e^{-(qⱼ - 1)²/2} ≤ 2 (d - 1) N^d e^{-v^{p₀}/2}`.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ}

/-- **The small-field event grows with its thresholds**: `qⱼ ≤ q'ⱼ` for every level and `t ≤ t'`
give `towerGood q t ⊆ towerGood q' t'`. -/
theorem towerGood_mono [NeZero L] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (k N : ℕ) [NeZero N] {q q' : Fin k → ℝ}
    {t t' : ℝ} (hq : ∀ j, q j ≤ q' j) (ht : t ≤ t') :
    towerGood ι L b k N q t ⊆ towerGood ι L b k N q' t' := by
  intro F hF
  simp only [towerGood, towerBox, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc] at hF ⊢
  exact ⟨fun c ↦ ⟨(neg_le_neg (hq c.1)).trans (hF.1 c).1, (hF.1 c).2.trans (hq c.1)⟩,
    fun p ↦ (hF.2 p).trans ht⟩

/-- **The lowered thresholds beat the level growth**: with `qᵢ = (v + (i + 1) log L / 2)^{p₀}`,
`v ≥ 3`, `p₀ v^{p₀-1} ≥ 28`, `L ≥ 2` and `d ≤ 6`, `∑ᵢ L^{d(i+1)} e^{-(qᵢ - 1)²/2} ≤ e^{-v^{p₀}/2}`;
each term is at most `e^{-v^{p₀}/2} 2^{-(i+1)}`, since `qᵢ ≥ 3` gives `(qᵢ - 1)² ≥ qᵢ` and
`qᵢ ≥ v^{p₀} + 14 (i + 1) log L`. -/
theorem sum_pow_mul_exp_towerThreshold_sub_one_le (hL2 : 2 ≤ L) {d : ℕ} (hd : d ≤ 6) (k : ℕ)
    {v : ℝ} (hv : 3 ≤ v) {p₀ : ℕ} (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) :
    ∑ i : Fin k, (L : ℝ) ^ (d * ((i : ℕ) + 1)) *
        Real.exp (-((v + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀ - 1) ^ 2 / 2) ≤
      Real.exp (-v ^ p₀ / 2) := by
  have hL : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hlogL : Real.log 2 ≤ Real.log L := Real.log_le_log two_pos hL
  have hp₀ : p₀ ≠ 0 := by
    rintro rfl
    norm_num at h28
  have hvp : 3 ≤ v ^ p₀ := hv.trans (le_self_pow₀ (by linarith) hp₀)
  have hterm : ∀ j : ℕ, (L : ℝ) ^ (d * (j + 1)) *
      Real.exp (-((v + ((j : ℝ) + 1) * Real.log L / 2) ^ p₀ - 1) ^ 2 / 2) ≤
      Real.exp (-v ^ p₀ / 2) * (1 / 2) ^ (j + 1) := by
    intro j
    set x := ((j : ℝ) + 1) * Real.log L / 2
    have hx : 0 ≤ x := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ L by linarith)
      positivity
    set q := (v + x) ^ p₀
    have hq : v ^ p₀ + 28 * x ≤ q := by
      refine le_trans ?_ (pow_add_mul_le_add_pow (by linarith) (by linarith) p₀)
      nlinarith
    have hq3 : 3 ≤ q := by linarith
    have hq1 : q ≤ (q - 1) ^ 2 := by nlinarith
    have hLpow : (L : ℝ) ^ (d * (j + 1)) = Real.exp ((d * ((j : ℝ) + 1)) * Real.log L) := by
      rw [show (d : ℝ) * ((j : ℝ) + 1) = ((d * (j + 1) : ℕ) : ℝ) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (by linarith)]
    have h2pow : ((1 : ℝ) / 2) ^ (j + 1) = Real.exp (-(((j : ℝ) + 1) * Real.log 2)) := by
      rw [Real.exp_neg, show ((j : ℝ) + 1) * Real.log 2 = ((j + 1 : ℕ) : ℝ) * Real.log 2 by
        push_cast; ring, Real.exp_nat_mul, Real.exp_log two_pos, one_div, inv_pow]
    rw [hLpow, h2pow, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hd' : (d : ℝ) ≤ 6 := by exact_mod_cast hd
    have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have h1 : (d : ℝ) * ((j : ℝ) + 1) * Real.log L ≤ 6 * ((j : ℝ) + 1) * Real.log L := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ L by linarith)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd' hj) this
    have h2 : ((j : ℝ) + 1) * Real.log 2 ≤ ((j : ℝ) + 1) * Real.log L :=
      mul_le_mul_of_nonneg_left hlogL hj
    simp only [x] at hq
    nlinarith
  calc ∑ i : Fin k, (L : ℝ) ^ (d * ((i : ℕ) + 1)) *
        Real.exp (-((v + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀ - 1) ^ 2 / 2)
      ≤ ∑ i : Fin k, Real.exp (-v ^ p₀ / 2) * (1 / 2) ^ ((i : ℕ) + 1) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = Real.exp (-v ^ p₀ / 2) * ((1 / 2) * ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ ≤ Real.exp (-v ^ p₀ / 2) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := sum_geometric_two_le k
        linarith
    _ = _ := mul_one _

/-- **The lowered thresholds beat the coordinate count**: with `qⱼ = (v + (j + 1) log L / 2)^{p₀}`
on the level `j`, `v ≥ 3`, `p₀ v^{p₀-1} ≥ 28`, odd `L ≥ 2` and `d = |ι| ≤ 6`, the basis
coordinates of all levels give `∑_{j, Υ} 2 e^{-(qⱼ - 1)²/2} ≤ 2 (d - 1) N^d e^{-v^{p₀}/2}`. -/
theorem sum_towerBasisIndex_exp_towerThreshold_sub_one_le [NeZero L] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (hL : Odd L) (hL2 : 2 ≤ L)
    (hd : Fintype.card ι ≤ 6) (k N : ℕ) [NeZero N] {v : ℝ} (hv : 3 ≤ v) {p₀ : ℕ}
    (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) :
    ∑ c : TowerBasisIndex ι L κ N k,
        2 * Real.exp (-((v + ((c.1 : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀ - 1) ^ 2 / 2) ≤
      2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * N ^ Fintype.card ι * Real.exp (-v ^ p₀ / 2) :=
  (sum_towerBasisIndex_exp_le b hL k N
      fun i ↦ (v + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀ - 1).trans
    (mul_le_mul_of_nonneg_left (sum_pow_mul_exp_towerThreshold_sub_one_le hL2 hd k hv h28)
      (by positivity))

end LatticeGauge.Abelian
