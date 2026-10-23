/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Pi.Interval
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.MeanInequalities

/-!
# Lattice sums of `(1 + ‖c‖)^{-(d-1)}` over boxes of `ℤ^d`

On `ℤ^d` with the sup norm, the box `‖c‖ ≤ R` has `(2R + 1)^d` points and the sphere `‖c‖ = k`
at most `2d (2k + 1)^{d-1}`; hence

  `∑_{‖c‖ ≤ R} (1 + ‖c‖)^{-(d-1)} ≤ d 2^d (R + 1)`

(`sum_one_add_norm_rpow_neg_le`), the sum of a kernel of order `1 - d` over a ball being of the
order of its radius. This is the lattice form of `∫_{|x| ≤ R} |x|^{1-d} dx = O(R)`.

## Main results

* `card_box_eq`: `#{c : ‖c‖ ≤ k} = (2k + 1)^d`.
* `card_sphere_le`: `#{c : ‖c‖ = k} ≤ 2d (2k + 1)^{d-1}`.
* `sum_one_add_norm_rpow_neg_le`.
* `sum_one_add_norm_rpow_neg_add_le`: `∑_{‖c‖ ≤ R} (1 + ‖c‖)^{-(d-1+α)} ≤
  d 2^d (R + 1)^{1-α}/(1 - α)`, `0 ≤ α < 1`, from `∑_{k ≤ R} (1 + k)^{-α} ≤ (R + 1)^{1-α}/(1 - α)`
  (`sum_range_one_add_rpow_neg_le`, the concavity step `mul_rpow_sub_one_le_sub`).

Searched (pin `d13f23b7`): `Mathlib/Analysis/PSeries`, `Mathlib/Analysis/Normed/Ring/Lemmas`,
`summable_one_div_norm_rpow`: summability of `‖c‖^{-p}` on `ℤ^d` for `p > d`, but no bound on
partial sums over boxes for `p < d`.
-/

@[expose] public section

open Finset

namespace LatticeSum

variable {d : ℕ}

/-- The box `‖c‖ ≤ k` of `ℤ^d`. -/
def box (d k : ℕ) : Finset (Fin d → ℤ) :=
  Icc (fun _ ↦ -(k : ℤ)) (fun _ ↦ (k : ℤ))

theorem mem_box {k : ℕ} {c : Fin d → ℤ} : c ∈ box d k ↔ ∀ i, |c i| ≤ k := by
  simp only [box, mem_Icc, Pi.le_def, abs_le]
  exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

theorem mem_box_iff_norm_le {k : ℕ} {c : Fin d → ℤ} : c ∈ box d k ↔ ‖c‖ ≤ k := by
  rw [mem_box, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  simp only [Int.norm_eq_abs]
  exact ⟨fun h i ↦ by exact_mod_cast h i, fun h i ↦ by exact_mod_cast h i⟩

theorem card_box_eq (k : ℕ) : #(box d k) = (2 * k + 1) ^ d := by
  rw [box, Pi.card_Icc, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  congr 1
  omega

/-- The sup norm of a lattice point, as a natural number. -/
def natNorm (c : Fin d → ℤ) : ℕ :=
  univ.sup fun i ↦ (c i).natAbs

theorem natNorm_le_iff {c : Fin d → ℤ} {k : ℕ} : natNorm c ≤ k ↔ c ∈ box d k := by
  rw [natNorm, Finset.sup_le_iff, mem_box]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have := h i (mem_univ i)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  · have := h i
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this

theorem natNorm_le_norm (c : Fin d → ℤ) : (natNorm c : ℝ) ≤ ‖c‖ := by
  rcases Nat.eq_zero_or_pos (natNorm c) with h | h
  · rw [h, Nat.cast_zero]
    exact norm_nonneg _
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup univ ⟨⟨0, by
      rcases d with _ | d
      · simp [natNorm] at h
      · omega⟩, mem_univ _⟩ fun i ↦ (c i).natAbs
    rw [natNorm, hi]
    have := norm_le_pi_norm c i
    rw [Int.norm_eq_abs] at this
    rw [Nat.cast_natAbs]
    exact_mod_cast this

/-- **The sphere `‖c‖ = k` has at most `2d (2k + 1)^{d-1}` points.** -/
theorem card_sphere_le (hd : 1 ≤ d) (k : ℕ) :
    (#{c ∈ box d k | natNorm c = k} : ℝ) ≤ 2 * d * (2 * k + 1) ^ (d - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : #{c ∈ box d 0 | natNorm c = 0} ≤ #(box d 0) := card_filter_le _ _
    rw [card_box_eq] at h1
    simp only [mul_zero, zero_add, one_pow] at h1
    have : (1 : ℝ) ≤ 2 * d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    calc (#{c ∈ box d 0 | natNorm c = 0} : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ 2 * d := this
      _ = 2 * d * (2 * ((0 : ℕ) : ℝ) + 1) ^ (d - 1) := by simp
  · have hsub : {c ∈ box d k | natNorm c = k} ⊆ box d k \ box d (k - 1) := by
      intro c hc
      simp only [mem_filter] at hc
      rw [mem_sdiff, ← natNorm_le_iff, ← natNorm_le_iff]
      exact ⟨hc.2.le, by omega⟩
    have hss : box d (k - 1) ⊆ box d k := fun c hc ↦ by
      rw [mem_box] at hc ⊢
      exact fun i ↦ (hc i).trans (by exact_mod_cast Nat.sub_le k 1)
    have h1 := card_le_card hsub
    rw [card_sdiff_of_subset hss, card_box_eq, card_box_eq] at h1
    have hk1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h2 : ((2 * k + 1) ^ d - (2 * (k - 1) + 1) ^ d : ℕ) =
        ((2 * k + 1 : ℝ) ^ d - (2 * k - 1) ^ d) := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) d)]
      push_cast
      rw [hk1]
      ring
    have h3 := abs_pow_sub_pow_le (2 * (k : ℝ) + 1) (2 * k - 1) d
    have hpos : (0 : ℝ) ≤ 2 * k - 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have ha : |2 * (k : ℝ) + 1| = 2 * k + 1 := abs_of_nonneg (by positivity)
    have hb : |2 * (k : ℝ) - 1| = 2 * k - 1 := abs_of_nonneg hpos
    rw [show (2 * (k : ℝ) + 1) - (2 * k - 1) = 2 by ring, abs_two, ha, hb,
      max_eq_left (by linarith)] at h3
    calc (#{c ∈ box d k | natNorm c = k} : ℝ) ≤
          ((2 * k + 1) ^ d - (2 * (k - 1) + 1) ^ d : ℕ) := by exact_mod_cast h1
      _ = (2 * k + 1 : ℝ) ^ d - (2 * k - 1) ^ d := h2
      _ ≤ |(2 * (k : ℝ) + 1) ^ d - (2 * k - 1) ^ d| := le_abs_self _
      _ ≤ 2 * d * (2 * k + 1) ^ (d - 1) := h3

/-- **The lattice sum of a kernel of order `1 - d` over a box**:
`∑_{‖c‖ ≤ R} (1 + ‖c‖)^{-(d-1)} ≤ d 2^d (R + 1)` on `ℤ^d`, `d ≥ 1`. -/
theorem sum_one_add_norm_rpow_neg_le (hd : 1 ≤ d) (R : ℕ) :
    ∑ c ∈ box d R, (1 + ‖c‖) ^ (-((d : ℝ) - 1)) ≤ d * 2 ^ d * (R + 1) := by
  have hmaps : ∀ c ∈ box d R, natNorm c ∈ range (R + 1) := fun c hc ↦ by
    rw [mem_range, Nat.lt_succ_iff, natNorm_le_iff]
    exact hc
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc ∑ k ∈ range (R + 1), ∑ c ∈ box d R with natNorm c = k, (1 + ‖c‖) ^ (-((d : ℝ) - 1))
      ≤ ∑ k ∈ range (R + 1), (d * 2 ^ d : ℝ) := by
        refine sum_le_sum fun k hk ↦ ?_
        have hkR : k ≤ R := Nat.lt_succ_iff.1 (mem_range.1 hk)
        have hsub : {c ∈ box d R | natNorm c = k} = {c ∈ box d k | natNorm c = k} := by
          ext c
          simp only [mem_filter]
          constructor
          · rintro ⟨-, h⟩
            exact ⟨natNorm_le_iff.1 h.le, h⟩
          · rintro ⟨-, h⟩
            exact ⟨natNorm_le_iff.1 (h.le.trans hkR), h⟩
        rw [hsub]
        have hterm : ∀ c ∈ ({c ∈ box d k | natNorm c = k} : Finset _),
            (1 + ‖c‖) ^ (-((d : ℝ) - 1)) ≤ (1 + (k : ℝ)) ^ (-((d : ℝ) - 1)) := fun c hc ↦ by
          simp only [mem_filter] at hc
          have h := natNorm_le_norm c
          rw [hc.2] at h
          have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
            have : (1 : ℝ) ≤ d := by exact_mod_cast hd
            linarith
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        calc ∑ c ∈ box d k with natNorm c = k, (1 + ‖c‖) ^ (-((d : ℝ) - 1))
            ≤ ∑ c ∈ box d k with natNorm c = k, (1 + (k : ℝ)) ^ (-((d : ℝ) - 1)) :=
              sum_le_sum hterm
          _ = #{c ∈ box d k | natNorm c = k} * (1 + (k : ℝ)) ^ (-((d : ℝ) - 1)) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ 2 * d * (2 * k + 1) ^ (d - 1) * (1 + (k : ℝ)) ^ (-((d : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_right (card_sphere_le hd k) (by positivity)
          _ ≤ d * 2 ^ d := by
              have hrp : (1 + (k : ℝ)) ^ (-((d : ℝ) - 1)) = ((1 + (k : ℝ)) ^ (d - 1))⁻¹ := by
                rw [Real.rpow_neg (by positivity), show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
                  rw [Nat.cast_sub hd, Nat.cast_one], Real.rpow_natCast]
              rw [hrp, mul_assoc, ← div_eq_mul_inv]
              have hq : ((2 * k + 1 : ℝ) ^ (d - 1)) / (1 + k) ^ (d - 1) ≤ 2 ^ (d - 1) := by
                rw [← div_pow]
                refine pow_le_pow_left₀ (by positivity) ?_ _
                rw [div_le_iff₀ (by positivity)]
                linarith
              calc 2 * d * ((2 * k + 1 : ℝ) ^ (d - 1) / (1 + k) ^ (d - 1))
                  ≤ 2 * d * 2 ^ (d - 1) := mul_le_mul_of_nonneg_left hq (by positivity)
                _ = d * 2 ^ d := by
                    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
                    simp only [Nat.add_sub_cancel, pow_succ]
                    push_cast
                    ring
    _ = d * 2 ^ d * (R + 1) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

/-- **The concavity step of `t ↦ t^a`**, `0 < a ≤ 1`: `a (k + 1)^{a-1} ≤ (k + 1)^a - k^a`. -/
theorem mul_rpow_sub_one_le_sub {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (k : ℕ) :
    a * (1 + (k : ℝ)) ^ (a - 1) ≤ (1 + (k : ℝ)) ^ a - (k : ℝ) ^ a := by
  have hk1 : (0 : ℝ) < 1 + k := by positivity
  set u := (k : ℝ) / (1 + k) with hudef
  have hu0 : 0 ≤ u := by positivity
  have hamgm := Real.geom_mean_le_arith_mean2_weighted ha0.le (by linarith : 0 ≤ 1 - a) hu0
    zero_le_one (by ring : a + (1 - a) = 1)
  rw [Real.one_rpow, mul_one] at hamgm
  have hk : (k : ℝ) = (1 + k) * u := by rw [hudef]; field_simp
  have hka : (k : ℝ) ^ a = (1 + k) ^ a * u ^ a := by rw [← Real.mul_rpow hk1.le hu0, ← hk]
  have hsub : (1 + (k : ℝ)) ^ (a - 1) = (1 + k) ^ a / (1 + k) := Real.rpow_sub_one hk1.ne' a
  have hpos : 0 ≤ (1 + (k : ℝ)) ^ a := by positivity
  rw [hka, hsub]
  have h1u : 1 - u = 1 / (1 + k) := by rw [hudef]; field_simp; ring
  calc a * ((1 + (k : ℝ)) ^ a / (1 + k)) = (1 + k) ^ a * (a * (1 - u)) := by
        rw [h1u]
        ring
    _ ≤ (1 + k) ^ a * (1 - u ^ a) := mul_le_mul_of_nonneg_left (by linarith) hpos
    _ = _ := by ring

/-- **`∑_{k ≤ R} (1 + k)^{-α} ≤ (R + 1)^{1-α} / (1 - α)`** for `0 ≤ α < 1`. -/
theorem sum_range_one_add_rpow_neg_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (R : ℕ) :
    ∑ k ∈ range (R + 1), (1 + (k : ℝ)) ^ (-α) ≤ ((R : ℝ) + 1) ^ (1 - α) / (1 - α) := by
  have ha : 0 < 1 - α := by linarith
  rw [le_div_iff₀ ha, sum_mul]
  have htel : ∑ k ∈ range (R + 1), ((1 + (k : ℝ)) ^ (1 - α) - (k : ℝ) ^ (1 - α)) =
      ((R : ℝ) + 1) ^ (1 - α) := by
    have := sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ (1 - α)) (R + 1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Real.zero_rpow ha.ne'] at this
    rw [sub_zero] at this
    rw [← this]
    refine sum_congr rfl fun k _ ↦ ?_
    ring_nf
  rw [← htel]
  refine sum_le_sum fun k _ ↦ ?_
  have h := mul_rpow_sub_one_le_sub ha (by linarith) k
  rw [show 1 - α - 1 = -α by ring] at h
  linarith

/-- **The lattice sum of a kernel of order `1 - d - α` over a box**:
`∑_{‖c‖ ≤ R} (1 + ‖c‖)^{-(d-1+α)} ≤ d 2^d (R + 1)^{1-α} / (1 - α)` on `ℤ^d`, `0 ≤ α < 1`. -/
theorem sum_one_add_norm_rpow_neg_add_le (hd : 1 ≤ d) (R : ℕ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    ∑ c ∈ box d R, (1 + ‖c‖) ^ (-((d : ℝ) - 1 + α)) ≤
      d * 2 ^ d * (((R : ℝ) + 1) ^ (1 - α) / (1 - α)) := by
  have hmaps : ∀ c ∈ box d R, natNorm c ∈ range (R + 1) := fun c hc ↦ by
    rw [mem_range, Nat.lt_succ_iff, natNorm_le_iff]
    exact hc
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  calc ∑ k ∈ range (R + 1), ∑ c ∈ box d R with natNorm c = k, (1 + ‖c‖) ^ (-((d : ℝ) - 1 + α))
      ≤ ∑ k ∈ range (R + 1), (d * 2 ^ d : ℝ) * (1 + (k : ℝ)) ^ (-α) := by
        refine sum_le_sum fun k hk ↦ ?_
        have hkR : k ≤ R := Nat.lt_succ_iff.1 (mem_range.1 hk)
        have hsub : {c ∈ box d R | natNorm c = k} = {c ∈ box d k | natNorm c = k} := by
          ext c
          simp only [mem_filter]
          constructor
          · rintro ⟨-, h⟩
            exact ⟨natNorm_le_iff.1 h.le, h⟩
          · rintro ⟨-, h⟩
            exact ⟨natNorm_le_iff.1 (h.le.trans hkR), h⟩
        rw [hsub]
        have hterm : ∀ c ∈ ({c ∈ box d k | natNorm c = k} : Finset _),
            (1 + ‖c‖) ^ (-((d : ℝ) - 1 + α)) ≤ (1 + (k : ℝ)) ^ (-((d : ℝ) - 1 + α)) :=
          fun c hc ↦ by
            simp only [mem_filter] at hc
            have h := natNorm_le_norm c
            rw [hc.2] at h
            exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        calc ∑ c ∈ box d k with natNorm c = k, (1 + ‖c‖) ^ (-((d : ℝ) - 1 + α))
            ≤ ∑ c ∈ box d k with natNorm c = k, (1 + (k : ℝ)) ^ (-((d : ℝ) - 1 + α)) :=
              sum_le_sum hterm
          _ = #{c ∈ box d k | natNorm c = k} * (1 + (k : ℝ)) ^ (-((d : ℝ) - 1 + α)) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ 2 * d * (2 * k + 1) ^ (d - 1) * (1 + (k : ℝ)) ^ (-((d : ℝ) - 1 + α)) :=
              mul_le_mul_of_nonneg_right (card_sphere_le hd k) (by positivity)
          _ ≤ d * 2 ^ d * (1 + (k : ℝ)) ^ (-α) := by
              have hsplit : (1 + (k : ℝ)) ^ (-((d : ℝ) - 1 + α)) =
                  ((1 + (k : ℝ)) ^ (d - 1))⁻¹ * (1 + (k : ℝ)) ^ (-α) := by
                rw [neg_add, Real.rpow_add (by positivity), Real.rpow_neg (by positivity),
                  show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hd, Nat.cast_one],
                  Real.rpow_natCast]
              rw [hsplit]
              have hq : ((2 * k + 1 : ℝ) ^ (d - 1)) * ((1 + (k : ℝ)) ^ (d - 1))⁻¹ ≤
                  2 ^ (d - 1) := by
                rw [← div_eq_mul_inv, ← div_pow]
                refine pow_le_pow_left₀ (by positivity) ?_ _
                rw [div_le_iff₀ (by positivity)]
                linarith
              have hpos : 0 ≤ (1 + (k : ℝ)) ^ (-α) := by positivity
              calc 2 * d * (2 * k + 1 : ℝ) ^ (d - 1) * (((1 + (k : ℝ)) ^ (d - 1))⁻¹ *
                    (1 + (k : ℝ)) ^ (-α))
                  = 2 * d * (((2 * k + 1 : ℝ) ^ (d - 1)) * ((1 + (k : ℝ)) ^ (d - 1))⁻¹) *
                    (1 + (k : ℝ)) ^ (-α) := by ring
                _ ≤ 2 * d * 2 ^ (d - 1) * (1 + (k : ℝ)) ^ (-α) := by gcongr
                _ = d * 2 ^ d * (1 + (k : ℝ)) ^ (-α) := by
                    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
                    simp only [Nat.add_sub_cancel, pow_succ]
                    push_cast
                    ring
    _ = d * 2 ^ d * ∑ k ∈ range (R + 1), (1 + (k : ℝ)) ^ (-α) := by rw [mul_sum]
    _ ≤ d * 2 ^ d * (((R : ℝ) + 1) ^ (1 - α) / (1 - α)) :=
        mul_le_mul_of_nonneg_left (sum_range_one_add_rpow_neg_le hα0 hα1 R) (by positivity)

end LatticeSum
