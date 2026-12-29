/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurTest
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Finite propagation and the geometric tail of a matrix inverse

Powers of a matrix of range `R` have range `n R`, for any distance satisfying the
triangle inequality. A polynomial approximation of the inverse therefore vanishes
between separated blocks. Its remainder is controlled in the Hilbert operator norm,
so the resulting inverse bound is a colour-block bound without a dimension factor.
-/

@[expose] public section

namespace Matrix

variable {ι Y 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Propagation adds under multiplication, including repeated labels. -/
theorem pow_apply_eq_zero_of_dist_lt (D : ι → ι → ℝ) (hD : ∀ i, D i i = 0)
    (htri : ∀ i j k, D i k ≤ D i j + D j k) {A : Matrix ι ι 𝕜} {R : ℝ}
    (hA : ∀ i j, R < D i j → A i j = 0) (n : ℕ) (i j : ι)
    (hij : (n : ℝ) * R < D i j) : (A ^ n) i j = 0 := by
  induction n generalizing i j with
  | zero =>
    have hne : i ≠ j := fun h ↦ by simp [h, hD] at hij
    simp [hne]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : (n : ℝ) * R < D i k
    · rw [ih i k hik, zero_mul]
    · have hkj : R < D k j := by
        have ht := htri i k j
        push_cast at hij
        nlinarith only [hij, ht, not_lt.1 hik]
      rw [hA k j hkj, mul_zero]

open scoped Matrix.Norms.L2Operator in
/-- The inverse between separated blocks is bounded by the tail of the geometric series.
All norms are Hilbert operator norms, including the entire colour block. -/
theorem l2_blockNorm_inv_le_of_finitePropagation [DecidableEq Y]
    (p : ι → Y) (D : Y → Y → ℝ) (hD : ∀ y, D y y = 0)
    (htri : ∀ x y z, D x z ≤ D x y + D y z) {K : Matrix ι ι 𝕜}
    (hK : IsUnit K) {R q M : ℝ} (hR : 0 ≤ R)
    (hprop : ∀ i j, R < D (p i) (p j) → K i j = 0)
    (c : 𝕜) (hq : ‖1 - c • K‖ ≤ q) (hM : ‖K⁻¹‖ ≤ M)
    (n : ℕ) (x y : Y) (hgap : ∀ m < n, (m : ℝ) * R < D x y) :
    blockNorm p p K⁻¹ x y ≤ q ^ n * M := by
  classical
  let B := 1 - c • K
  have hB : ∀ i j, R < D (p i) (p j) → B i j = 0 := by
    intro i j hij
    have hne : i ≠ j := fun h ↦ (not_lt_of_ge hR) (by simpa [h, hD] using hij)
    simp [B, hprop i j hij, hne]
  have hpow (m : ℕ) (hm : m < n) (i j : ι) (hi : p i = x) (hj : p j = y) :
      (B ^ m) i j = 0 :=
    pow_apply_eq_zero_of_dist_lt (fun i j ↦ D (p i) (p j)) (fun i ↦ hD (p i))
      (fun i j k ↦ htri (p i) (p j) (p k)) hB m i j (by simpa [hi, hj] using hgap m hm)
  have hpoly : blockNorm p p (c • ∑ m ∈ Finset.range n, B ^ m) x y = 0 := by
    apply l2_blockNorm_eq_zero_of_apply_eq_zero
    intro i j hi hj
    simp only [Matrix.smul_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_zero fun m hm ↦ hpow m (Finset.mem_range.1 hm) i j hi hj,
      smul_zero]
  have hgeom := congrArg (fun A : Matrix ι ι 𝕜 ↦ A * K⁻¹) (geom_sum_mul_neg B n)
  have hmul : K * K⁻¹ = 1 := mul_nonsing_inv K ((isUnit_iff_isUnit_det _).1 hK)
  have htail : K⁻¹ = c • ∑ m ∈ Finset.range n, B ^ m + B ^ n * K⁻¹ := by
    rw [show 1 - B = c • K by simp [B], Matrix.mul_smul, Matrix.smul_mul,
      mul_assoc, hmul, mul_one,
      sub_mul, one_mul] at hgeom
    exact eq_add_of_sub_eq hgeom.symm
  rw [htail]
  refine (l2_blockNorm_add_le p p _ _ x y).trans ?_
  rw [hpoly, zero_add]
  refine (l2_blockNorm_le_l2_opNorm p p _ x y).trans ((norm_mul_le _ _).trans ?_)
  have hpowNorm : ∀ r : ℕ, ‖B ^ r‖ ≤ ‖B‖ ^ r := by
    intro r
    induction r with
    | zero => simpa using l2_opNorm_one_le (n := ι) (𝕜 := 𝕜)
    | succ n ih =>
      simpa only [pow_succ] using (norm_mul_le (B ^ n) B).trans
        (mul_le_mul_of_nonneg_right ih (norm_nonneg B))
  exact mul_le_mul ((hpowNorm n).trans (by gcongr)) hM (norm_nonneg _)
    (pow_nonneg ((norm_nonneg B).trans hq) n)

open scoped Matrix.Norms.L2Operator in
/-- Exponential decay from finite propagation, with the exact rate `-log q / R`.
The proof keeps the colour-block operator norm and the ceiling of the distance. -/
theorem l2_blockNorm_inv_le_exp_of_finitePropagation [DecidableEq Y]
    (p : ι → Y) (D : Y → Y → ℝ) (hD : ∀ y, D y y = 0)
    (htri : ∀ x y z, D x z ≤ D x y + D y z) {K : Matrix ι ι 𝕜}
    (hK : IsUnit K) {R q M : ℝ} (hR : 0 < R) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hprop : ∀ i j, R < D (p i) (p j) → K i j = 0)
    (c : 𝕜) (hq : ‖1 - c • K‖ ≤ q) (hM : ‖K⁻¹‖ ≤ M) (x y : Y) :
    blockNorm p p K⁻¹ x y ≤ M * Real.exp (Real.log q / R * D x y) := by
  have h := l2_blockNorm_inv_le_of_finitePropagation p D hD htri hK hR.le hprop c hq hM
    ⌈D x y / R⌉₊ x y (fun m hm ↦ (lt_div_iff₀ hR).1 (Nat.lt_ceil.1 hm))
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  refine h.trans ?_
  rw [mul_comm _ M]
  apply mul_le_mul_of_nonneg_left _ hM₀
  calc
    q ^ ⌈D x y / R⌉₊ = Real.exp ((⌈D x y / R⌉₊ : ℝ) * Real.log q) := by
      rw [Real.exp_nat_mul, Real.exp_log hq₀]
    _ ≤ Real.exp (Real.log q / R * D x y) := by
      apply Real.exp_le_exp.2
      have hceil := mul_le_mul_of_nonpos_right (Nat.le_ceil (D x y / R))
        (Real.log_nonpos hq₀.le hq₁.le)
      convert hceil using 1
      ring

end Matrix
