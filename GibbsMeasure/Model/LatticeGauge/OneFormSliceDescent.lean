/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.OneFormSliceFlat

/-!
# The descent of the line sums to the sub-blocks

On the torus `(ℤ/n)^ι` with the blocks of side `L ^ j` and `L ^ (j + 1)`, `L ^ (j + 1) ∣ n`, a block
of side `L ^ (j + 1)` is the union of its `L^d` sub-blocks of side `L ^ j`
(`card_filter_subCorner`), and a straight line of length `L ^ (j + 1)` is the concatenation of `L`
lines of length `L ^ j`. Hence **the line sum of level `j + 1` is the sum of the `L^{d+1}` line
sums of level `j`** from the sub-blocks shifted by `s L^j e μ`, `s < L`
(`blockLineSum_succ_eq`, T. Bałaban, CMP 99 (1985), 389, (3.15) at `U = 1`, the averaging `Q_0` of
CMP 98 (1985), Sect. C iterated), and by Cauchy–Schwarz
`‖Q_{j+1}‖² ≤ L^{d+1} ∑ ‖Q_j‖²` (`norm_blockLineSum_succ_sq_le`). In the weights `a ℓ^{-d-4}` of
CMP 99 (3.16) the coarse line sums are controlled by the fine ones with a gain `L^{-3}`: this is
how the slice of the multiscale `1`-form coercivity controls the line sums of a coarse level on a
region of finer cells, where (3.16) has only the fine bonds.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {E : Type*}
  [NormedAddCommGroup E]

omit [Fintype ι] in
/-- **Block corners are translation covariant under multiples of the side**. -/
theorem blockCorner_add_mul_pow_smul_single {L j : ℕ} (hL : 0 < L) (hLn : L ^ j ∣ n)
    (x : ι → ZMod n) (μ : ι) (s : ℕ) :
    blockCorner L j (x + (s * L ^ j) • (Pi.single μ 1 : ι → ZMod n)) =
      blockCorner L j x + (s * L ^ j) • (Pi.single μ 1 : ι → ZMod n) := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    have e : ∀ z : ι → ZMod n, z + ((s + 1) * L ^ j) • (Pi.single μ 1 : ι → ZMod n) =
        (z + (s * L ^ j) • (Pi.single μ 1 : ι → ZMod n)) +
          (L ^ j) • (Pi.single μ 1 : ι → ZMod n) := fun z ↦ by
      rw [add_mul, one_mul, add_smul, add_assoc]
    rw [e x, blockCorner_add_pow_smul_single hL hLn, ih, e (blockCorner L j x)]

omit [Fintype ι] [DecidableEq ι] in
/-- The sub-block of a site lies in its block: `c_{j+1}(c_j(x)) = c_{j+1}(x)`. -/
theorem blockCorner_succ_blockCorner {L : ℕ} (hL : 0 < L) (j : ℕ) (x : ι → ZMod n) :
    blockCorner L (j + 1) (blockCorner L j x) = blockCorner L (j + 1) x :=
  blockCorner_eq_of_le hL (Nat.le_succ j) (blockCorner_blockCorner hL j x)

/-- **Sums over a block are sums over its sub-blocks**. -/
theorem sum_filter_blockCorner_succ_eq {M : Type*} [AddCommMonoid M] {L : ℕ} (hL : 0 < L)
    (j : ℕ) (y : ι → ZMod n) (g : (ι → ZMod n) → M) :
    ∑ x ∈ univ.filter (fun x ↦ blockCorner L (j + 1) x = y), g x =
      ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
          blockCorner L j y' = y' ∧ blockCorner L (j + 1) y' = y),
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y'), g x := by
  rw [← sum_fiberwise_of_maps_to (g := blockCorner L j)
    (t := univ.filter (fun y' : ι → ZMod n ↦
      blockCorner L j y' = y' ∧ blockCorner L (j + 1) y' = y)) fun x hx ↦ by
      rw [mem_filter] at hx ⊢
      exact ⟨mem_univ _, blockCorner_blockCorner hL j x, by
        rw [blockCorner_succ_blockCorner hL]; exact hx.2⟩]
  refine sum_congr rfl fun y' hy' ↦ ?_
  have hy'2 := (mem_filter.1 hy').2.2
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro hx
  rw [← blockCorner_succ_blockCorner hL, hx, hy'2]

/-- **A block of side `L ^ (j + 1)` has `L^d` sub-blocks of side `L ^ j`**. -/
theorem card_filter_subCorner {L j : ℕ} (hL : 0 < L) (hLn : L ^ (j + 1) ∣ n) {y : ι → ZMod n}
    (hy : blockCorner L (j + 1) y = y) :
    (univ.filter (fun y' : ι → ZMod n ↦
      blockCorner L j y' = y' ∧ blockCorner L (j + 1) y' = y)).card = L ^ Fintype.card ι := by
  have hLn' : L ^ j ∣ n := (pow_dvd_pow L (Nat.le_succ j)).trans hLn
  have h := sum_filter_blockCorner_succ_eq hL j y (fun _ ↦ (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at h
  have hc : ∀ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
      blockCorner L j y' = y' ∧ blockCorner L (j + 1) y' = y),
      (univ.filter fun x ↦ blockCorner L j x = y').card = (L ^ j) ^ Fintype.card ι := by
    intro y' hy'
    have := card_filter_blockCorner_eq (ι := ι) hL hLn' y'
    rwa [(mem_filter.1 hy').2.1] at this
  rw [sum_congr rfl hc, sum_const, smul_eq_mul] at h
  have hB := card_filter_blockCorner_eq (ι := ι) hL hLn y
  rw [hy] at hB
  have key : (univ.filter (fun y' : ι → ZMod n ↦
      blockCorner L j y' = y' ∧ blockCorner L (j + 1) y' = y)).card * (L ^ j) ^ Fintype.card ι =
      L ^ Fintype.card ι * (L ^ j) ^ Fintype.card ι := by
    rw [← h, hB, pow_succ, mul_pow, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (pow_pos hL j) _) key

/-- **The descent of the line sums** (flat): the line sum of level `j + 1` is the sum of the
`L^{d+1}` line sums of level `j` from the sub-blocks of the block shifted by `s L^j e μ`, `s < L`:
`Q_{j+1} A (y, μ) = ∑_{s < L} ∑_{y' ⊆ y} Q_j A (y' + s L^j e μ, μ)`. -/
theorem blockLineSum_succ_eq {L j : ℕ} (hL : 0 < L) (hLn : L ^ (j + 1) ∣ n)
    (A : ι → (ι → ZMod n) → E) (μ : ι) (y : ι → ZMod n) :
    blockLineSum L (j + 1) A μ y = ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
        blockCorner L j y' = y' ∧ blockCorner L (j + 1) y' = y),
      blockLineSum L j A μ (y' + (s * L ^ j) • (Pi.single μ 1 : ι → ZMod n)) := by
  have hLn' : L ^ j ∣ n := (pow_dvd_pow L (Nat.le_succ j)).trans hLn
  have hsplit : ∀ (f : ℕ → E) (a b : ℕ), ∑ t ∈ range (a * b), f t =
      ∑ s ∈ range a, ∑ t ∈ range b, f (s * b + t) := by
    intro f a b
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
  have htr : ∀ y' : ι → ZMod n, blockCorner L j y' = y' → ∀ s : ℕ,
      blockLineSum L j A μ (y' + (s * L ^ j) • (Pi.single μ 1 : ι → ZMod n)) =
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y'), ∑ t ∈ range (L ^ j),
          A μ (x + (s * L ^ j + t) • Pi.single μ 1) := by
    intro y' _ s
    set v : ι → ZMod n := (s * L ^ j) • (Pi.single μ 1 : ι → ZMod n) with hv
    rw [blockLineSum]
    refine sum_nbij' (fun x ↦ x - v) (fun x ↦ x + v) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      (fun x _ ↦ by simp) (fun x _ ↦ by simp) (fun x _ ↦ ?_)
    · rw [mem_filter] at hx ⊢
      refine ⟨mem_univ _, ?_⟩
      have := blockCorner_add_mul_pow_smul_single hL hLn' (x - v) μ s
      rw [← hv, sub_add_cancel, hx.2] at this
      exact add_right_cancel this.symm
    · rw [mem_filter] at hx ⊢
      exact ⟨mem_univ _, by rw [hv, blockCorner_add_mul_pow_smul_single hL hLn', hx.2]⟩
    · refine sum_congr rfl fun t _ ↦ ?_
      rw [add_smul, ← hv, ← add_assoc, sub_add_cancel]
  rw [blockLineSum, sum_filter_blockCorner_succ_eq hL j y]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y' hy' ↦ ?_
  simp only [htr y' (mem_filter.1 hy').2.1]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [pow_succ', hsplit]

/-- **The coarse line sums are controlled by the fine ones**:
`‖Q_{j+1} A (y, μ)‖² ≤ L^{d+1} ∑_{s < L} ∑_{y' ⊆ y} ‖Q_j A (y' + s L^j e μ, μ)‖²`. -/
theorem norm_blockLineSum_succ_sq_le {L j : ℕ} (hL : 0 < L) (hLn : L ^ (j + 1) ∣ n)
    (A : ι → (ι → ZMod n) → E) (μ : ι) {y : ι → ZMod n} (hy : blockCorner L (j + 1) y = y) :
    ‖blockLineSum L (j + 1) A μ y‖ ^ 2 ≤ (L : ℝ) ^ (Fintype.card ι + 1) *
      ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
          blockCorner L j y' = y' ∧ blockCorner L (j + 1) y' = y),
        ‖blockLineSum L j A μ (y' + (s * L ^ j) • (Pi.single μ 1 : ι → ZMod n))‖ ^ 2 := by
  set S' := univ.filter (fun y' : ι → ZMod n ↦
    blockCorner L j y' = y' ∧ blockCorner L (j + 1) y' = y) with hS'
  rw [blockLineSum_succ_eq hL hLn, ← sum_product', ← sum_product']
  calc ‖∑ p ∈ range L ×ˢ S',
        blockLineSum L j A μ (p.2 + (p.1 * L ^ j) • (Pi.single μ 1 : ι → ZMod n))‖ ^ 2
      ≤ (∑ p ∈ range L ×ˢ S',
          ‖blockLineSum L j A μ (p.2 + (p.1 * L ^ j) • (Pi.single μ 1 : ι → ZMod n))‖) ^ 2 := by
        gcongr; exact norm_sum_le _ _
    _ ≤ ((range L ×ˢ S').card : ℝ) * ∑ p ∈ range L ×ˢ S',
          ‖blockLineSum L j A μ (p.2 + (p.1 * L ^ j) • (Pi.single μ 1 : ι → ZMod n))‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = _ := by
        rw [card_product, card_range, hS', card_filter_subCorner hL hLn hy]
        push_cast
        ring

end LatticeGauge.Multiscale
