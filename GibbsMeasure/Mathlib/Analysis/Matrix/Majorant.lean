/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul

/-!
# Entrywise majorants of composites of kernels

A kernel `T : Matrix m n R` with entries in a normed ring is dominated by a real kernel `M` if
`‖T c b‖ ≤ M c b` for every entry. Along a sequence of index types `n 0, n 1, …`, the composite
`T (k - 1) * ⋯ * T 0` of kernels `T j : n j → n (j + 1)` (`Matrix.towerProd`) is dominated by
the composite of the majorants (`Matrix.norm_towerProd_apply_le`), whose row and column sums are
at most the products of the row and column sums of the factors
(`Matrix.sum_towerProd_apply_le_prod`, `Matrix.sum_towerProd_apply_le_prod'`).

For one-step majorants of the form `aⱼ Pⱼ + εⱼ Eⱼ` with `aⱼ ≤ e^{εⱼ}`, `Pⱼ` of row (column) sums
at most `1` and `Eⱼ` of row (column) sums at most `C`, the row (column) sums of the composite
majorant are at most `exp ((1 + C) ∑ εⱼ)` (`Finset.prod_add_mul_le_exp_sum`): a bound uniform
in the number of steps when `∑ εⱼ` is. This is the induction of T. Bałaban, *Averaging
operations for lattice gauge theories*, CMP 98 (1985), 17, (143)–(146), and the multiplication
of one-step majorants in the uniform majorant of the averaging composites ([CA] §10.6, Lemma
uniform-majorant), with the inequalities (142) between Bałaban's localized kernels replaced by
row and column sums; the Schur test (`Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum_le`) turns
these into `ℓ²` operator bounds.

Searched (pin `d13f23b7`): Mathlib has the row-sum operator norm (`Matrix.linfty_opNorm`) and
its submultiplicativity, but no composite of a sequence of rectangular kernels and no entrywise
domination of products.

## References

* T. Bałaban, *Averaging operations for lattice gauge theories*, Comm. Math. Phys. 98 (1985),
  17–51, (139)–(146).
* [CA] *Theorem 0: complete account*, §10.6, Lemma (analyticity in the flux and a uniform
  majorant).
-/

@[expose] public section

open Finset

namespace Matrix

variable {n : ℕ → Type*} [∀ j, Fintype (n j)] [DecidableEq (n 0)]

/-- **The composite of a sequence of kernels** `T j : n j → n (j + 1)`:
`towerProd T k = T (k - 1) * ⋯ * T 0`, and `towerProd T 0 = 1`. -/
def towerProd {R : Type*} [Semiring R] (T : (j : ℕ) → Matrix (n (j + 1)) (n j) R) :
    (k : ℕ) → Matrix (n k) (n 0) R
  | 0 => 1
  | k + 1 => T k * towerProd T k

@[simp]
theorem towerProd_zero {R : Type*} [Semiring R] (T : (j : ℕ) → Matrix (n (j + 1)) (n j) R) :
    towerProd T 0 = 1 :=
  rfl

theorem towerProd_succ {R : Type*} [Semiring R] (T : (j : ℕ) → Matrix (n (j + 1)) (n j) R)
    (k : ℕ) : towerProd T (k + 1) = T k * towerProd T k :=
  rfl

/-- **The composite of dominated kernels is dominated by the composite of the majorants**:
if `‖T j c b‖ ≤ M j c b` for every step and entry, then `‖(T (k - 1) ⋯ T 0) c a‖ ≤
(M (k - 1) ⋯ M 0) c a`. -/
theorem norm_towerProd_apply_le {R : Type*} [NormedRing R] [NormOneClass R]
    {T : (j : ℕ) → Matrix (n (j + 1)) (n j) R} {M : (j : ℕ) → Matrix (n (j + 1)) (n j) ℝ}
    (hM : ∀ j c b, ‖T j c b‖ ≤ M j c b) (k : ℕ) (c : n k) (a : n 0) :
    ‖towerProd T k c a‖ ≤ towerProd M k c a := by
  induction k with
  | zero =>
    by_cases h : c = a
    · subst h
      simp
    · simp [one_apply_ne h]
  | succ k ih =>
    rw [towerProd_succ, towerProd_succ, mul_apply, mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul (hM k c b) (ih b) (norm_nonneg _) ((norm_nonneg _).trans (hM k c b))

/-- The composite of non-negative kernels is non-negative. -/
theorem towerProd_nonneg {M : (j : ℕ) → Matrix (n (j + 1)) (n j) ℝ}
    (hM : ∀ j c b, 0 ≤ M j c b) (k : ℕ) (c : n k) (a : n 0) : 0 ≤ towerProd M k c a := by
  induction k with
  | zero =>
    by_cases h : c = a
    · subst h
      simp
    · simp [one_apply_ne h]
  | succ k ih =>
    rw [towerProd_succ, mul_apply]
    exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (hM k c b) (ih b)

/-- **Row sums multiply**: if the row sums of the non-negative kernels `M j` are at most `m j`,
those of the composite `M (k - 1) ⋯ M 0` are at most `∏_{j < k} m j`. -/
theorem sum_towerProd_apply_le_prod {M : (j : ℕ) → Matrix (n (j + 1)) (n j) ℝ}
    (hM : ∀ j c b, 0 ≤ M j c b) {m : ℕ → ℝ} (hm : ∀ j, 0 ≤ m j)
    (hrow : ∀ j c, ∑ b, M j c b ≤ m j) (k : ℕ) (c : n k) :
    ∑ a, towerProd M k c a ≤ ∏ j ∈ range k, m j := by
  induction k with
  | zero =>
    simp [one_apply]
  | succ k ih =>
    simp only [towerProd_succ, mul_apply]
    rw [Finset.sum_comm]
    calc ∑ b, ∑ a, M k c b * towerProd M k b a
        = ∑ b, M k c b * ∑ a, towerProd M k b a := by simp only [Finset.mul_sum]
      _ ≤ ∑ b, M k c b * ∏ j ∈ range k, m j :=
          Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (ih b) (hM k c b)
      _ = (∑ b, M k c b) * ∏ j ∈ range k, m j := by rw [Finset.sum_mul]
      _ ≤ m k * ∏ j ∈ range k, m j :=
          mul_le_mul_of_nonneg_right (hrow k c) (Finset.prod_nonneg fun j _ ↦ hm j)
      _ = ∏ j ∈ range (k + 1), m j := by rw [Finset.prod_range_succ, mul_comm]

/-- **Column sums multiply**: if the column sums of the non-negative kernels `M j` are at most
`m j`, those of the composite `M (k - 1) ⋯ M 0` are at most `∏_{j < k} m j`. -/
theorem sum_towerProd_apply_le_prod' {M : (j : ℕ) → Matrix (n (j + 1)) (n j) ℝ}
    (hM : ∀ j c b, 0 ≤ M j c b) {m : ℕ → ℝ} (hm : ∀ j, 0 ≤ m j)
    (hcol : ∀ j b, ∑ c, M j c b ≤ m j) (k : ℕ) (a : n 0) :
    ∑ c, towerProd M k c a ≤ ∏ j ∈ range k, m j := by
  induction k with
  | zero =>
    simp [one_apply]
  | succ k ih =>
    simp only [towerProd_succ, mul_apply]
    rw [Finset.sum_comm]
    calc ∑ b, ∑ c, M k c b * towerProd M k b a
        = ∑ b, (∑ c, M k c b) * towerProd M k b a := by simp only [Finset.sum_mul]
      _ ≤ ∑ b, m k * towerProd M k b a :=
          Finset.sum_le_sum fun b _ ↦
            mul_le_mul_of_nonneg_right (hcol k b) (towerProd_nonneg hM k b a)
      _ = m k * ∑ b, towerProd M k b a := by rw [Finset.mul_sum]
      _ ≤ m k * ∏ j ∈ range k, m j := mul_le_mul_of_nonneg_left ih (hm k)
      _ = ∏ j ∈ range (k + 1), m j := by rw [Finset.prod_range_succ, mul_comm]

end Matrix

/-- **Products of one-step factors `aⱼ + C εⱼ` with `aⱼ ≤ e^{εⱼ}`**: for `εⱼ, C ≥ 0`,
`∏_{j < k} (aⱼ + C εⱼ) ≤ exp ((1 + C) ∑_{j < k} εⱼ)`. -/
theorem Finset.prod_add_mul_le_exp_sum {a ε : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha0 : ∀ j, 0 ≤ a j) (ha : ∀ j, a j ≤ Real.exp (ε j)) (hε : ∀ j, 0 ≤ ε j) (k : ℕ) :
    ∏ j ∈ range k, (a j + C * ε j) ≤ Real.exp ((1 + C) * ∑ j ∈ range k, ε j) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ ↦ by have := ha0 j; have := hε j; positivity)
    fun j _ ↦ ?_
  have h1 : 1 + C * ε j ≤ Real.exp (C * ε j) := by
    have := Real.add_one_le_exp (C * ε j)
    linarith
  calc a j + C * ε j ≤ Real.exp (ε j) + Real.exp (ε j) * (C * ε j) := by
        have : 1 ≤ Real.exp (ε j) := Real.one_le_exp (hε j)
        have : 0 ≤ C * ε j := mul_nonneg hC (hε j)
        nlinarith [ha j]
    _ = Real.exp (ε j) * (1 + C * ε j) := by ring
    _ ≤ Real.exp (ε j) * Real.exp (C * ε j) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp ((1 + C) * ε j) := by rw [← Real.exp_add]; ring_nf
