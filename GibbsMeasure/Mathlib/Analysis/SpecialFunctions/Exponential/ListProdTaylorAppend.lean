/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.ListProdTaylor

/-!
# Homogeneous parts of a product of exponentials of a concatenation

The part of degree `k` of the Taylor expansion of `exp x₁ ⋯ exp x_m exp y₁ ⋯ exp y_n` is the
Cauchy product of those of `X` and of `Y` (`List.expProdTaylor_succ_sub_append`); the Taylor
polynomials commute with algebra homomorphisms (`List.expProdTaylor_map_algHom`); in a commutative
algebra the part of degree `k` is `(∑ xᵢ)^k / k!` (`List.expProdTaylor_succ_sub_eq_smul_sum_pow`).
-/

@[expose] public section

namespace List

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The homogeneous parts of the empty product: `1` in degree `0`, `0` otherwise. -/
theorem expProdTaylor_succ_sub_nil (k : ℕ) :
    expProdTaylor (k + 1) ([] : List 𝔸) - expProdTaylor k [] = if k = 0 then 1 else 0 := by
  rcases k with _ | k <;> simp

/-- **The homogeneous parts of a concatenation** are the Cauchy product of the homogeneous parts:
`(T_{k+1} - T_k)(X ++ Y) = ∑_{j ≤ k} (T_{j+1} - T_j)(X) (T_{k-j+1} - T_{k-j})(Y)`. -/
theorem expProdTaylor_succ_sub_append (k : ℕ) (X Y : List 𝔸) :
    expProdTaylor (k + 1) (X ++ Y) - expProdTaylor k (X ++ Y) =
      ∑ j ∈ Finset.range (k + 1), (expProdTaylor (j + 1) X - expProdTaylor j X) *
        (expProdTaylor (k - j + 1) Y - expProdTaylor (k - j) Y) := by
  induction X generalizing k with
  | nil =>
    rw [Finset.sum_range_succ', List.nil_append]
    simp
  | cons x X ih =>
    conv_lhs => rw [List.cons_append, expProdTaylor_succ_sub_cons]
    have hL : ∀ i ∈ Finset.range (k + 1), ((i.factorial : ℝ)⁻¹ • x ^ i) *
        (expProdTaylor (k + 1 - i) (X ++ Y) - expProdTaylor (k - i) (X ++ Y)) =
        ∑ j ∈ Finset.range (k - i + 1), ((i.factorial : ℝ)⁻¹ • x ^ i) *
          ((expProdTaylor (j + 1) X - expProdTaylor j X) *
            (expProdTaylor (k - i - j + 1) Y - expProdTaylor (k - i - j) Y)) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [show k + 1 - i = k - i + 1 by omega, ih, Finset.mul_sum]
    rw [Finset.sum_congr rfl hL]
    conv_rhs =>
      enter [2, m]
      rw [expProdTaylor_succ_sub_cons, Finset.sum_mul]
    rw [Finset.sum_comm' (s := Finset.range (k + 1)) (t := fun m ↦ Finset.range (m + 1))
      (t' := Finset.range (k + 1)) (s' := fun i ↦ Finset.Ico i (k + 1))
      (fun m i ↦ by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Finset.sum_Ico_eq_sum_range, show k + 1 - i = k - i + 1 by omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ k - i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [show i + j + 1 - i = j + 1 by omega, show i + j - i = j by omega,
      show k - (i + j) = k - i - j by omega, mul_assoc]

/-- **The Taylor polynomials of a product of exponentials commute with algebra homomorphisms**:
`T_n (X.map f) = f (T_n X)`. -/
theorem expProdTaylor_map_algHom {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹]
    (f : 𝔸 →ₐ[ℝ] 𝔹) (n : ℕ) (X : List 𝔸) :
    expProdTaylor n (X.map f) = f (expProdTaylor n X) := by
  induction X generalizing n with
  | nil => rcases n with _ | n <;> simp
  | cons x X ih =>
    simp only [List.map_cons, expProdTaylor_cons, ih, map_sum, map_mul, map_smul, map_pow]

/-- **The homogeneous parts in a commutative algebra**: the part of degree `k` of
`exp x₁ ⋯ exp x_m` is `(x₁ + ⋯ + x_m)^k / k!`. -/
theorem expProdTaylor_succ_sub_eq_smul_sum_pow {𝔸 : Type*} [NormedCommRing 𝔸]
    [NormedAlgebra ℝ 𝔸] (k : ℕ) (X : List 𝔸) :
    expProdTaylor (k + 1) X - expProdTaylor k X = (k.factorial : ℝ)⁻¹ • X.sum ^ k := by
  induction X generalizing k with
  | nil => rcases k with _ | k <;> simp
  | cons x X ih =>
    rw [expProdTaylor_succ_sub_cons, sum_cons, add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hc : (k.factorial : ℝ)⁻¹ * (k.choose j : ℝ) =
        (j.factorial : ℝ)⁻¹ * ((k - j).factorial : ℝ)⁻¹ := by
      rw [Nat.cast_choose ℝ hjk]
      have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
      have h2 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
      have h3 : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      field_simp
    rw [show k + 1 - j = k - j + 1 by omega, ih, smul_mul_smul_comm,
      mul_comm (x ^ j * X.sum ^ (k - j)) _, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, hc]

end List

/-- info: 'List.expProdTaylor_succ_sub_nil'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms List.expProdTaylor_succ_sub_nil

/-- info: 'List.expProdTaylor_succ_sub_append'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms List.expProdTaylor_succ_sub_append

/-- info: 'List.expProdTaylor_map_algHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms List.expProdTaylor_map_algHom

/-- info: 'List.expProdTaylor_succ_sub_eq_smul_sum_pow'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms List.expProdTaylor_succ_sub_eq_smul_sum_pow
