/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurTest
public import GibbsMeasure.Mathlib.Analysis.Matrix.PrincipalCovariance

/-!
# Hilbert block bounds from colour-fibre bounds

Localizing the input and summing squared output norms gives the native Hilbert
block norm. A bound on each output colour fibre costs the square root of the
number of sites in the block. It costs no factor for the number of colours.
Zero extension permits arbitrary subsets of the ambient output coordinates.
-/

@[expose] public section

open Finset
open scoped NNReal Matrix.Norms.L2Operator

namespace Matrix

variable {Y m n 𝕜 : Type*} [DecidableEq Y] [Fintype m] [Fintype n]
  [DecidableEq n] [RCLike 𝕜]

/-- A bound for the squared output norm of every input supported in one block
bounds the Hilbert operator norm of that block. -/
theorem l2_blockNorm_le_of_sum_norm_sq_mulVec_le {p : m → Y} {q : n → Y}
    {A : Matrix m n 𝕜} {y z : Y} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ f : n → 𝕜, (∀ j, f j ≠ 0 → q j = z) →
      ∑ i ∈ univ.filter (fun i ↦ p i = y), ‖(A *ᵥ f) i‖ ^ 2 ≤
        C ^ 2 * ∑ j, ‖f j‖ ^ 2) :
    blockNorm p q A y z ≤ C := by
  classical
  unfold blockNorm
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le hC fun f ↦ ?_
  let f' : n → 𝕜 := fun j ↦ if q j = z then f j else 0
  have hf' : ∀ j, f' j ≠ 0 → q j = z := by
    intro j hj
    by_contra hz
    exact hj (by simp [f', hz])
  have heq : ∑ i, ‖(blockIndicator p q A y z *ᵥ f) i‖ ^ 2 =
      ∑ i ∈ univ.filter (fun i ↦ p i = y), ‖(A *ᵥ f') i‖ ^ 2 := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : p i = y
    · simp only [hi, ↓reduceIte]
      congr 2
      simp only [mulVec, dotProduct, blockIndicator_apply, hi, true_and, f']
      exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    · rw [blockIndicator_mulVec_apply_of_ne p q A f hi]
      simp [hi]
  rw [heq]
  refine (hA f' hf').trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C))
  exact sum_le_sum fun j _ ↦ by dsimp only [f']; split_ifs <;> simp

/-- Uniform bounds on ambient output colour fibres imply a Hilbert block bound
with the exact site multiplicity. The selected output coordinates may omit sites
or colours; extension by zero retains the same estimate. -/
theorem l2_blockNorm_le_of_norm_extend_fiber_le
    {X η : Type*} [Fintype X] [Fintype η]
    {e : m → X × η} (he : Function.Injective e) (p : X → Y) (q : n → Y)
    (A : Matrix m n 𝕜) {y z : Y} {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ f : n → 𝕜, (∀ j, f j ≠ 0 → q j = z) → ∀ x, p x = y →
      ‖WithLp.toLp 2 (fun a ↦ Function.extend e (A *ᵥ f) 0 (x, a))‖ ≤
        B * √(∑ j, ‖f j‖ ^ 2)) :
    blockNorm (fun i ↦ p (e i).1) q A y z ≤
      B * √((univ.filter fun x ↦ p x = y).card : ℝ) := by
  classical
  refine l2_blockNorm_le_of_sum_norm_sq_mulVec_le (by positivity) fun f hf ↦ ?_
  have hsum :
      ∑ i ∈ univ.filter (fun i ↦ p (e i).1 = y), ‖(A *ᵥ f) i‖ ^ 2 =
      ∑ x ∈ univ.filter (fun x ↦ p x = y),
        ‖WithLp.toLp 2 (fun a ↦ Function.extend e (A *ᵥ f) 0 (x, a))‖ ^ 2 := by
    simp only [norm_toLp_extend_fiber_eq he, Real.sq_sqrt (sum_nonneg
      fun i (_ : i ∈ univ.filter _) ↦ sq_nonneg ‖(A *ᵥ f) i‖)]
    simp only [sum_filter]
    simp_rw [ite_sum_zero]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_eq_single (e i).1]
    · by_cases hi : p (e i).1 = y <;> simp [hi]
    · intro x _ hx
      by_cases hp : p x = y <;> simp [hp, Ne.symm hx]
    · simp
  rw [hsum]
  calc
    _ ≤ ∑ _x ∈ univ.filter (fun x ↦ p x = y),
        (B * √(∑ j, ‖f j‖ ^ 2)) ^ 2 := by
      exact sum_le_sum fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _)
        (hA f hf x (mem_filter.1 hx).2) 2
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, mul_pow, Real.sq_sqrt (sum_nonneg
        fun j (_ : j ∈ univ) ↦ sq_nonneg ‖f j‖), mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      ring

/-- Testing every colour vector at one input site suffices for the whole input
block, even when the selected input coordinates omit sites or colours. -/
theorem l2_blockNorm_le_of_norm_extend_single_le
    {X η ζ : Type*} [Fintype X] [Fintype η] [Fintype ζ]
    {e : m → X × η} (he : Function.Injective e)
    {r : n → Y × ζ} (hr : Function.Injective r) (p : X → Y)
    (A : Matrix m n 𝕜) {y z : Y} {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ v : EuclideanSpace 𝕜 ζ, ∀ x, p x = y →
      ‖WithLp.toLp 2 (fun a ↦ Function.extend e
        (A *ᵥ fun j ↦ if (r j).1 = z then v (r j).2 else 0) 0 (x, a))‖ ≤ B * ‖v‖) :
    blockNorm (fun i ↦ p (e i).1) (fun j ↦ (r j).1) A y z ≤
      B * √((univ.filter fun x ↦ p x = y).card : ℝ) := by
  classical
  refine l2_blockNorm_le_of_norm_extend_fiber_le he p (fun j ↦ (r j).1) A hB
    fun f hf x hx ↦ ?_
  let v : EuclideanSpace 𝕜 ζ :=
    WithLp.toLp 2 (fun a ↦ Function.extend r f 0 (z, a))
  have hv : ‖v‖ ≤ √(∑ j, ‖f j‖ ^ 2) := by
    rw [norm_toLp_extend_fiber_eq hr]
    exact Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun j _ _ ↦ sq_nonneg ‖f j‖)
  have hsrc : (fun j ↦ if (r j).1 = z then v (r j).2 else 0) = f := by
    funext j
    by_cases hj : (r j).1 = z
    · simp only [hj, ↓reduceIte]
      change Function.extend r f 0 (z, (r j).2) = f j
      rw [show (z, (r j).2) = r j from Prod.ext hj.symm rfl, hr.extend_apply]
    · simp only [hj, ↓reduceIte]
      by_contra h
      exact hj (hf j (Ne.symm h))
  have hb := hA v x hx
  rw [hsrc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hv hB)

end Matrix

namespace Matrix

variable {Y m n 𝕜 : Type*} [Fintype Y] [DecidableEq Y]
  [Fintype m] [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- With one output block, its weighted row sum bounds both Schur sums. -/
theorem l2_blockSchurNorm_const_row_le
    (w : Y → Y → ℝ≥0) (q : n → Y) (A : Matrix m n 𝕜) (x : Y)
    {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∑ c, (w x c : ℝ) * blockNorm (fun _ : m ↦ x) q A x c ≤ C) :
    (blockSchurNorm w (fun _ : m ↦ x) q A : ℝ) ≤ C := by
  have hz (y c : Y) (hy : x ≠ y) :
      blockNorm (fun _ : m ↦ x) q A y c = 0 := by
    have he : blockIndicator (fun _ : m ↦ x) q A y c = 0 := by
      ext i j
      simp [blockIndicator_apply, hy]
    rw [blockNorm, he, norm_zero]
  refine l2_blockSchurNorm_le_of_sum_mul_le hC (fun y ↦ ?_) fun c ↦ ?_
  · by_cases hy : x = y
    · subst y
      exact hrow
    · simp only [hz y _ hy, mul_zero, sum_const_zero]
      exact hC
  · rw [sum_eq_single x]
    · exact (single_le_sum (fun z _ ↦ mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
        (mem_univ c)).trans hrow
    · intro y _ hy
      rw [hz y c hy.symm, mul_zero]
    · simp

/-- A matrix between two fixed blocks retains their full weight in the Schur norm. -/
theorem l2_norm_le_blockSchurNorm_const
    (w : Y → Y → ℝ≥0) (A : Matrix m n 𝕜) (x y : Y) :
    (w x y : ℝ) * ‖A‖ ≤
      blockSchurNorm w (fun _ : m ↦ x) (fun _ : n ↦ y) A := by
  have he : blockNorm (fun _ : m ↦ x) (fun _ : n ↦ y) A x y = ‖A‖ := by
    have hb : blockIndicator (fun _ : m ↦ x) (fun _ : n ↦ y) A x y = A := by
      ext i j
      simp [blockIndicator_apply]
    rw [blockNorm, hb]
  rw [← he]
  exact (single_le_sum (fun z _ ↦ mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
    (mem_univ y)).trans (sum_mul_blockNorm_le_blockSchurNorm norm_nonneg _ _ A x)


omit [Fintype Y] in
/-- A colour-fibre bound controls a single output block with its exact Hilbert norm. -/
theorem l2_blockNorm_const_row_le_of_norm_single_le
    {ζ : Type*} [Fintype ζ] {r : n → Y × ζ} (hr : Function.Injective r)
    (A : Matrix m n 𝕜) (x z : Y) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ v : EuclideanSpace 𝕜 ζ,
      ‖WithLp.toLp 2 (A *ᵥ fun j ↦ if (r j).1 = z then v (r j).2 else 0)‖ ≤ B * ‖v‖) :
    blockNorm (fun _ : m ↦ x) (fun j ↦ (r j).1) A x z ≤ B := by
  classical
  let e : m → Unit × m := fun i ↦ ((), i)
  have he : Function.Injective e := fun _ _ h ↦ congrArg Prod.snd h
  have h := l2_blockNorm_le_of_norm_extend_single_le he hr (fun _ : Unit ↦ x)
    A (y := x) (z := z) hB (fun v u _ ↦ ?_)
  · simpa only [Finset.filter_true, card_univ, Fintype.card_unique, Nat.cast_one,
      Real.sqrt_one, mul_one] using h
  · have hv : WithLp.toLp 2 (fun a ↦ Function.extend e
        (A *ᵥ fun j ↦ if (r j).1 = z then v (r j).2 else 0) 0 (u, a)) =
      WithLp.toLp 2 (A *ᵥ fun j ↦ if (r j).1 = z then v (r j).2 else 0) := by
      ext i
      exact he.extend_apply _ _ i
    rw [hv]
    exact hA v


end Matrix
