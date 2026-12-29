/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedKernelTransfer
public import GibbsMeasure.Model.LatticeGauge.Abelian.MeanScaleDiff

/-!
# The gauge function of the multi-level kernel transfer is Lipschitz, uniformly in the depth

The gauge function `χ = retainedKernelGauge` of the multi-level kernel transfer
(`iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero`) is, on each level `i`, the `C¹`
centre interpolation of side `L^{K-i}` of the contour potential on `Λ_{K-i}`, read on
`(ℤ/L^{K-i} n_i)^ι` (`retainedKernelGauge_term_eq`). Hence
(`abs_retainedKernelGauge_add_single_sub_le`):

**For odd `L ≥ 3`, every domain sequence and every field with `|X| ≤ B`,
`|χ(x + e_ν) - χ(x)| ≤ 18 d B` on the finest torus.**

Quantifiers: the constant `18 d` is fixed before `L`, the volume `N`, the depth `K`, the domains
`Ω` and the field. Per level the first difference is at most `9 / (4 h)` times the potential
(`abs_centreBumpInterp_add_single_sub_le`, `h = ⌊L^{K-i}/2⌋`), the potential of `K - i` steps at
most `2 d (L^{K-i} - 1) B` (`abs_iterContourPotential_le`), and `9 / (4 h) · 2 d (L^{K-i} - 1) =
9 d` for odd `L^{K-i}` (`div_mul_two_mul_sub_one_mul_eq`); a link meets the blocks of `Λ` of at most
two levels (`eq_of_towerIndex_mem_levelSites`), so no sum over the levels enters.
-/

@[expose] public section

open Finset

namespace LatticeGauge

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

/-- `9 / (4 h) · 2 d (n - 1) B = 9 d B` for odd `n > 1`, `h = ⌊n/2⌋`. -/
theorem div_mul_two_mul_sub_one_mul_eq {n : ℕ} (hno : Odd n) (hn : 1 < n) (d B : ℝ) :
    9 / (4 * ((n / 2 : ℕ) : ℝ)) * (2 * d * ((n : ℝ) - 1) * B) = 9 * d * B := by
  have h2 : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    have h := Nat.odd_iff.1 hno
    exact_mod_cast (by omega : n = 2 * (n / 2) + 1)
  have hh : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by
    have : 0 < n / 2 := by omega
    exact_mod_cast this
  rw [h2, div_mul_eq_mul_div, div_eq_iff (by positivity)]
  ring

/-- info:
'LatticeGauge.div_mul_two_mul_sub_one_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms div_mul_two_mul_sub_one_mul_eq

/-- **The first differences of one level of the gauge function**: for odd `L ≥ 3` and `|X| ≤ B`,
the term of the level `i` changes by at most `9 d B` along a link. -/
theorem abs_retainedKernelGauge_term_add_single_sub_le (hLo : Odd L) (hL : 3 ≤ L)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ l, |X l| ≤ B) {i : ℕ} (hi : i ≤ K) (x : ι → ZMod (towerSize L N K)) (ν : ι) :
    |(if towerIndex L N K i (x + Pi.single ν 1) ∈ levelSites L N K Ω i then
        iterContourPotential L (towerSize L N i) (K - i)
            (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X)
            (towerIndex L N K i (x + Pi.single ν 1)) *
          ∏ μ, centreBumpFactor (L ^ (K - i))
            (((((x + Pi.single ν 1 : ι → ZMod (towerSize L N K)) μ).val % L ^ (K - i) : ℕ) : ℤ) -
              ((L ^ (K - i) / 2 : ℕ) : ℤ) : ℤ)
        else 0) -
      (if towerIndex L N K i x ∈ levelSites L N K Ω i then
        iterContourPotential L (towerSize L N i) (K - i)
            (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X)
            (towerIndex L N K i x) *
          ∏ μ, centreBumpFactor (L ^ (K - i))
            ((((x μ).val % L ^ (K - i) : ℕ) : ℤ) - ((L ^ (K - i) / 2 : ℕ) : ℤ) : ℤ)
        else 0)| ≤ 9 * Fintype.card ι * B := by
  rw [retainedKernelGauge_term_eq Ω X hi, retainedKernelGauge_term_eq Ω X hi,
    siteCast_add_single]
  set φ : (ι → ZMod (towerSize L N i)) → ℝ := fun z ↦ if z ∈ levelSites L N K Ω i then
    iterContourPotential L (towerSize L N i) (K - i)
      (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X) z else 0 with hφ
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hP : ∀ z, |φ z| ≤ 2 * Fintype.card ι * ((L : ℝ) ^ (K - i) - 1) * B := fun z ↦ by
    have hb := abs_iterContourPotential_le (by omega) (K - i)
      (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X) hB z fun l _ ↦ by
        rw [show l = ⟨l.site, l.dir⟩ from rfl, linkTransport_apply]
        exact hX _
    simp only [hφ]
    split_ifs
    · exact hb
    · rw [abs_zero]
      exact hb.trans' (abs_nonneg _)
  rcases Nat.eq_or_lt_of_le hi with hiK | hiK
  · -- the finest level: the potential of `0` steps vanishes
    have h0 : φ = 0 := by
      funext z
      simp only [hφ, Pi.zero_apply]
      split_ifs
      · rw [iterContourPotential_linkTransport_congr (show K - i = 0 by omega)
          (towerSize_eq_towerSize_towerSize_sub L N hi)
          ((towerSize_eq_towerSize_towerSize_sub L N hi).trans (by rw [show K - i = 0 by omega]))]
        rfl
      · rfl
    rw [h0, map_zero, Pi.zero_apply, Pi.zero_apply, sub_self, abs_zero]
    positivity
  · have hpow : 1 < L ^ (K - i) := Nat.one_lt_pow (by omega) (by omega)
    have h := abs_centreBumpInterp_add_single_sub_le (hLo.pow) hpow φ
      (siteCast (towerSize_eq_pow_mul (L := L) (N := N) hi) x) ν
    refine h.trans ((mul_le_mul_of_nonneg_left (hP _) (by positivity)).trans (le_of_eq ?_))
    have e := div_mul_two_mul_sub_one_mul_eq hLo.pow hpow (Fintype.card ι) B
    rw [Nat.cast_pow] at e
    exact e

/-- info:
'LatticeGauge.abs_retainedKernelGauge_term_add_single_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_retainedKernelGauge_term_add_single_sub_le

/-- **The gauge function of the multi-level kernel transfer is Lipschitz, uniformly in the depth**:
for odd `L ≥ 3`, a domain sequence and `|X| ≤ B`, `|χ(x + e_ν) - χ(x)| ≤ 18 d B` on the finest
torus; the constant `18 d` is fixed before `L`, the volume, the depth, the domains and the field. -/
theorem abs_retainedKernelGauge_add_single_sub_le (hLo : Odd L) (hL : 3 ≤ L) {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ l, |X l| ≤ B) (x : ι → ZMod (towerSize L N K)) (ν : ι) :
    |retainedKernelGauge L N K Ω X (x + Pi.single ν 1) - retainedKernelGauge L N K Ω X x| ≤
      18 * Fintype.card ι * B := by
  set S₁ : Finset (Fin (K + 1)) := univ.filter fun i ↦
    towerIndex L N K i (x + Pi.single ν 1) ∈ levelSites L N K Ω i
  set S₂ : Finset (Fin (K + 1)) := univ.filter fun i ↦ towerIndex L N K i x ∈ levelSites L N K Ω i
  have hcard (y : ι → ZMod (towerSize L N K)) :
      (univ.filter fun i : Fin (K + 1) ↦ towerIndex L N K i y ∈ levelSites L N K Ω i).card ≤ 1 :=
    card_le_one.2 fun a ha b hb ↦ Fin.ext (eq_of_towerIndex_mem_levelSites hΩ
      (Nat.le_of_lt_succ a.2) (Nat.le_of_lt_succ b.2) (mem_filter.1 ha).2 (mem_filter.1 hb).2)
  have hS : (S₁ ∪ S₂).card ≤ 2 := (card_union_le _ _).trans (add_le_add (hcard _) (hcard _))
  rw [retainedKernelGauge_eq_sum_ite, retainedKernelGauge_eq_sum_ite, ← sum_sub_distrib]
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_subset (subset_univ (S₁ ∪ S₂)) fun i _ hi ↦ ?_]
  · refine (sum_le_sum fun i _ ↦ abs_retainedKernelGauge_term_add_single_sub_le hLo hL Ω X hB hX
      (Nat.le_of_lt_succ i.2) x ν).trans ?_
    rw [sum_const, nsmul_eq_mul]
    calc ((S₁ ∪ S₂).card : ℝ) * (9 * Fintype.card ι * B) ≤ 2 * (9 * Fintype.card ι * B) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)
      _ = 18 * Fintype.card ι * B := by ring
  · rw [mem_union, mem_filter, mem_filter, not_or] at hi
    rw [ite_eq_right fun h ↦ hi.1 ⟨mem_univ _, h⟩, ite_eq_right fun h ↦ hi.2 ⟨mem_univ _, h⟩,
      sub_self, abs_zero]

/-- info:
'LatticeGauge.abs_retainedKernelGauge_add_single_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_retainedKernelGauge_add_single_sub_le

end LatticeGauge
