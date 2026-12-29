/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TowerPositive

/-!
# Coercivity of a tower from one-step coercivity

A tower of steps `q j : Y j → Y (j + 1)` (`Matrix.towerConstraint`, `Matrix.towerSlice`) with a
form `c j` (a curl) and a slice `σ j` (a gauge fixing) on every level. This file owns the passage
from one-step coercivity to coercivity of the whole tower, with an explicit constant.

## Main results

* `Matrix.dotProduct_self_le_pow_mul_towerConstraint`: if every level `j < k` satisfies
  `‖x‖² ≤ a ‖c_j x‖² + b ‖q_j x‖² + s ‖σ_j x‖²` and `‖c_{j+1} q_j x‖² ≤ ρ ‖c_j x‖²`, then
  `‖x‖² ≤ Λ^k (‖c_0 x‖² + ∑_{j < k} ‖σ_j Q_j x‖² + ‖Q_k x‖²)`, `Λ = 1 + a + b + s + b ρ`.
* `Matrix.div_pow_mul_dotProduct_self_le_dotProduct_towerSlice`: then the augmented form of a form
  `A ≥ c_0ᵀ c_0` is coercive: `min(1, w) Λ^{-k} ‖x‖² ≤ ⟨x, (A + Sᵀ S + w Q_kᵀ Q_k) x⟩`, `S` the
  slice of the tower.
* `Matrix.dotProduct_self_le_mul_transpose_mulVec_of_mul_eq_one`: a right inverse `J` of `Q` with
  `‖J y‖² ≤ C ‖y‖²` gives `‖η‖² ≤ C ‖Qᵀ η‖²`.
* `Matrix.dotProduct_self_le_pow_mul_transpose_towerConstraint_mulVec`: steps with
  `‖η‖² ≤ C ‖q_jᵀ η‖²` give `‖η‖² ≤ C^k ‖Q_kᵀ η‖²` for the composed constraint.

The constant grows with the depth `k`; it does not depend on the sizes of the levels. This is the
shape of the axial-gauge coercivity of the Gaussian tower of lattice gauge theory at the flat
background (T. Bałaban, CMP 95 (1984), §1, the kernel argument (1.69)–(1.72), here with
constants).

Searched (ONE-LOOP r15 `searches.txt`, entries 2-*, 2m): no tower coercivity with an explicit
constant in the carrier, lgt or Mathlib at the pin (only the qualitative
`Matrix.posDef_towerSlice_iff`).
-/

@[expose] public section

open Finset

namespace Matrix

universe u v w

/-- **Coercivity of a tower from one-step coercivity**: let `q j : Y j → Y (j + 1)` be the steps of
a tower, `c j` a form on the fields of level `j` (the curl) and `σ j` a slice of level `j` (the
gauge fixing). If every level satisfies the one-step bound
`‖x‖² ≤ a ‖c_j x‖² + b ‖q_j x‖² + s ‖σ_j x‖²` and the steps contract the forms,
`‖c_{j+1} q_j x‖² ≤ ρ ‖c_j x‖²`, for the levels `j < k`, then on the finest fields
`‖x‖² ≤ Λ^k (‖c_0 x‖² + ∑_{j < k} ‖σ_j Q_j x‖² + ‖Q_k x‖²)`, `Λ = 1 + a + b + s + b ρ`,
`Q_j = q_{j-1} ⋯ q_0` the composed constraint (`Matrix.towerConstraint`). -/
theorem dotProduct_self_le_pow_mul_towerConstraint {a b s ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (k : ℕ) :
    ∀ {Y : ℕ → Type u} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] {P : ℕ → Type v}
      [∀ j, Fintype (P j)] {G : ℕ → Type w} [∀ j, Fintype (G j)]
      (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ) (c : ∀ j, Matrix (P j) (Y j) ℝ)
      (σ : ∀ j, Matrix (G j) (Y j) ℝ),
      (∀ j < k, ∀ x : Y j → ℝ, x ⬝ᵥ x ≤ a * ((c j *ᵥ x) ⬝ᵥ (c j *ᵥ x)) +
        b * ((q j *ᵥ x) ⬝ᵥ (q j *ᵥ x)) + s * ((σ j *ᵥ x) ⬝ᵥ (σ j *ᵥ x))) →
      (∀ j < k, ∀ x : Y j → ℝ, (c (j + 1) *ᵥ (q j *ᵥ x)) ⬝ᵥ (c (j + 1) *ᵥ (q j *ᵥ x)) ≤
        ρ * ((c j *ᵥ x) ⬝ᵥ (c j *ᵥ x))) →
      ∀ x : Y 0 → ℝ, x ⬝ᵥ x ≤ (1 + a + b + s + b * ρ) ^ k *
        ((c 0 *ᵥ x) ⬝ᵥ (c 0 *ᵥ x) + ∑ j ∈ range k,
          (σ j *ᵥ (towerConstraint q j *ᵥ x)) ⬝ᵥ (σ j *ᵥ (towerConstraint q j *ᵥ x)) +
          (towerConstraint q k *ᵥ x) ⬝ᵥ (towerConstraint q k *ᵥ x)) := by
  induction k with
  | zero =>
    intro Y _ _ P _ G _ q c σ _ _ x
    have h0 : 0 ≤ (c 0 *ᵥ x) ⬝ᵥ (c 0 *ᵥ x) := sum_nonneg fun i _ ↦ mul_self_nonneg _
    simp only [pow_zero, one_mul, range_zero, sum_empty, add_zero, towerConstraint_zero,
      one_mulVec]
    linarith
  | succ k ih =>
    intro Y _ _ P _ G _ q c σ h1 h2 x
    have hIH := ih (Y := fun j ↦ Y (j + 1)) (fun j ↦ q (j + 1)) (fun j ↦ c (j + 1))
      (fun j ↦ σ (j + 1)) (fun j hj ↦ h1 (j + 1) (by omega)) (fun j hj ↦ h2 (j + 1) (by omega))
      (q 0 *ᵥ x)
    have e1 : ∀ j, towerConstraint q (j + 1) *ᵥ x =
        towerConstraint (Y := fun j ↦ Y (j + 1)) (fun j ↦ q (j + 1)) j *ᵥ (q 0 *ᵥ x) :=
      fun j ↦ by rw [towerConstraint_succ, mulVec_mulVec]
    rw [sum_range_succ']
    simp only [e1, towerConstraint_zero, one_mulVec]
    set Λ := 1 + a + b + s + b * ρ with hΛ
    set M := Λ ^ k with hM
    set C0 := (c 0 *ᵥ x) ⬝ᵥ (c 0 *ᵥ x)
    set Sg := (σ 0 *ᵥ x) ⬝ᵥ (σ 0 *ᵥ x)
    set C1 := (c (0 + 1) *ᵥ (q 0 *ᵥ x)) ⬝ᵥ (c (0 + 1) *ᵥ (q 0 *ᵥ x))
    set Sm := ∑ j ∈ range k, (σ (j + 1) *ᵥ (towerConstraint (Y := fun j ↦ Y (j + 1))
      (fun j ↦ q (j + 1)) j *ᵥ (q 0 *ᵥ x))) ⬝ᵥ (σ (j + 1) *ᵥ (towerConstraint
        (Y := fun j ↦ Y (j + 1)) (fun j ↦ q (j + 1)) j *ᵥ (q 0 *ᵥ x)))
    set T := (towerConstraint (Y := fun j ↦ Y (j + 1)) (fun j ↦ q (j + 1)) k *ᵥ (q 0 *ᵥ x)) ⬝ᵥ
      (towerConstraint (Y := fun j ↦ Y (j + 1)) (fun j ↦ q (j + 1)) k *ᵥ (q 0 *ᵥ x))
    have hC0 : 0 ≤ C0 := sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hSg : 0 ≤ Sg := sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hSm : 0 ≤ Sm := sum_nonneg fun j _ ↦ sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hT : 0 ≤ T := sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hΛ1 : 1 ≤ Λ := by
      have : 0 ≤ b * ρ := mul_nonneg hb hρ
      linarith
    have hM1 : 1 ≤ M := one_le_pow₀ hΛ1
    have hx := h1 0 (Nat.succ_pos k) x
    have hc := h2 0 (Nat.succ_pos k) x
    have hI : (q 0 *ᵥ x) ⬝ᵥ (q 0 *ᵥ x) ≤ M * (C1 + Sm + T) := hIH
    have p1 : b * ((q 0 *ᵥ x) ⬝ᵥ (q 0 *ᵥ x)) ≤ b * (M * (C1 + Sm + T)) :=
      mul_le_mul_of_nonneg_left hI hb
    have p2 : b * M * C1 ≤ b * M * (ρ * C0) :=
      mul_le_mul_of_nonneg_left hc (mul_nonneg hb (by linarith))
    have p3 : a * C0 ≤ a * M * C0 := by
      have := mul_le_mul_of_nonneg_left hM1 (mul_nonneg ha hC0)
      linarith
    have p4 : s * Sg ≤ s * M * Sg := by
      have := mul_le_mul_of_nonneg_left hM1 (mul_nonneg hs hSg)
      linarith
    have q1 : (a + b * ρ) * (M * C0) ≤ Λ * (M * C0) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith) hC0)
      linarith
    have q2 : b * (M * (Sm + T)) ≤ Λ * (M * (Sm + T)) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith) (by linarith))
      linarith [mul_nonneg hb hρ]
    have q3 : s * (M * Sg) ≤ Λ * (M * Sg) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith) hSg)
      linarith [mul_nonneg hb hρ]
    rw [pow_succ]
    nlinarith [hx, p1, p2, p3, p4, q1, q2, q3]

/-- **Coercivity of the augmented form of a tower**: under the hypotheses of
`Matrix.dotProduct_self_le_pow_mul_towerConstraint`, for a form `A` dominating the form of `c 0`
(`‖c_0 x‖² ≤ ⟨x, A x⟩`), the slice `S` of the tower with the slices `σ j` of all levels
(`Matrix.towerSlice`) and a weight `w > 0` of the composed constraint `Q = Q_k`,
`min(1, w) Λ^{-k} ‖x‖² ≤ ⟨x, (A + Sᵀ S + w Qᵀ Q) x⟩`, `Λ = 1 + a + b + s + b ρ`. -/
theorem div_pow_mul_dotProduct_self_le_dotProduct_towerSlice {a b s ρ w : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (hw : 0 < w) (k : ℕ)
    {Y : ℕ → Type u} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] {P : ℕ → Type v}
    [∀ j, Fintype (P j)] {G : ℕ → Type w} [∀ j, Fintype (G j)]
    (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ) (c : ∀ j, Matrix (P j) (Y j) ℝ)
    (σ : ∀ j, Matrix (G j) (Y j) ℝ)
    (h1 : ∀ j < k, ∀ x : Y j → ℝ, x ⬝ᵥ x ≤ a * ((c j *ᵥ x) ⬝ᵥ (c j *ᵥ x)) +
      b * ((q j *ᵥ x) ⬝ᵥ (q j *ᵥ x)) + s * ((σ j *ᵥ x) ⬝ᵥ (σ j *ᵥ x)))
    (h2 : ∀ j < k, ∀ x : Y j → ℝ, (c (j + 1) *ᵥ (q j *ᵥ x)) ⬝ᵥ (c (j + 1) *ᵥ (q j *ᵥ x)) ≤
      ρ * ((c j *ᵥ x) ⬝ᵥ (c j *ᵥ x)))
    {A : Matrix (Y 0) (Y 0) ℝ} (hA : ∀ x, (c 0 *ᵥ x) ⬝ᵥ (c 0 *ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (x : Y 0 → ℝ) :
    min 1 w / (1 + a + b + s + b * ρ) ^ k * (x ⬝ᵥ x) ≤
      x ⬝ᵥ ((A + (towerSlice q (σ 0) (fun j ↦ σ (j + 1)) k)ᵀ *
        towerSlice q (σ 0) (fun j ↦ σ (j + 1)) k +
        w • ((towerConstraint q k)ᵀ * towerConstraint q k)) *ᵥ x) := by
  have key := dotProduct_self_le_pow_mul_towerConstraint ha hb hs hρ k q c σ h1 h2 x
  set Λ := 1 + a + b + s + b * ρ with hΛ
  have hΛ0 : 0 < Λ ^ k := pow_pos (by have := mul_nonneg hb hρ; linarith) k
  set f : ℕ → ℝ := fun j ↦ (σ j *ᵥ (towerConstraint q j *ᵥ x)) ⬝ᵥ
    (σ j *ᵥ (towerConstraint q j *ᵥ x)) with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j ↦ sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hS : x ⬝ᵥ (((towerSlice q (σ 0) (fun j ↦ σ (j + 1)) k)ᵀ *
      towerSlice q (σ 0) (fun j ↦ σ (j + 1)) k) *ᵥ x) = ∑ j ∈ range (k + 1), f j := by
    rw [transpose_towerSlice_mul_self, towerPullback_eq_sum, add_mulVec, dotProduct_add,
      sum_range_succ', add_comm]
    congr 1
    · rw [Matrix.sum_mulVec, dotProduct_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [dotProduct_transpose_mul_mul_mulVec, dotProduct_transpose_mul_self_mulVec]
    · rw [dotProduct_transpose_mul_self_mulVec]
      simp only [hf, towerConstraint_zero, one_mulVec]
  have hQ : x ⬝ᵥ (((towerConstraint q k)ᵀ * towerConstraint q k) *ᵥ x) =
      (towerConstraint q k *ᵥ x) ⬝ᵥ (towerConstraint q k *ᵥ x) :=
    dotProduct_transpose_mul_self_mulVec _ x
  have hsum : ∑ j ∈ range k, f j ≤ ∑ j ∈ range (k + 1), f j := by
    rw [sum_range_succ]
    linarith [hf0 k]
  rw [add_mulVec, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul,
    hS, hQ, smul_eq_mul]
  set C0 := (c 0 *ᵥ x) ⬝ᵥ (c 0 *ᵥ x)
  set T := (towerConstraint q k *ᵥ x) ⬝ᵥ (towerConstraint q k *ᵥ x)
  have hC0 : 0 ≤ C0 := sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hT : 0 ≤ T := sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hm1 : min 1 w ≤ 1 := min_le_left _ _
  have hmw : min 1 w ≤ w := min_le_right _ _
  have hm0 : 0 ≤ min 1 w := le_min zero_le_one hw.le
  have hsn : 0 ≤ ∑ j ∈ range k, f j := sum_nonneg fun j _ ↦ hf0 j
  calc min 1 w / Λ ^ k * (x ⬝ᵥ x) ≤ min 1 w / Λ ^ k * (Λ ^ k * (C0 + ∑ j ∈ range k, f j + T)) :=
        mul_le_mul_of_nonneg_left key (div_nonneg hm0 hΛ0.le)
    _ = min 1 w * (C0 + ∑ j ∈ range k, f j + T) := by field_simp
    _ ≤ x ⬝ᵥ (A *ᵥ x) + ∑ j ∈ range (k + 1), f j + w * T := by
        nlinarith [hA x, mul_le_mul_of_nonneg_right hm1 hC0, mul_le_mul_of_nonneg_right hm1 hsn,
          mul_le_mul_of_nonneg_right hmw hT]

/-- **A bounded right inverse bounds the transpose from below**: if `Q J = 1` and
`‖J y‖² ≤ C ‖y‖²` for every `y`, then `‖η‖² ≤ C ‖Qᵀ η‖²` for every `η` (`‖η‖² = ⟨Qᵀ η, J η⟩`
and Cauchy–Schwarz). -/
theorem dotProduct_self_le_mul_transpose_mulVec_of_mul_eq_one {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] {Q : Matrix m n ℝ} {J : Matrix n m ℝ} (hQJ : Q * J = 1) {C : ℝ}
    (hJ : ∀ y, (J *ᵥ y) ⬝ᵥ (J *ᵥ y) ≤ C * (y ⬝ᵥ y)) (η : m → ℝ) :
    η ⬝ᵥ η ≤ C * ((Qᵀ *ᵥ η) ⬝ᵥ (Qᵀ *ᵥ η)) := by
  have e : η ⬝ᵥ η = (Qᵀ *ᵥ η) ⬝ᵥ (J *ᵥ η) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, hQJ, one_mulVec]
  have cs : ((Qᵀ *ᵥ η) ⬝ᵥ (J *ᵥ η)) ^ 2 ≤
      ((Qᵀ *ᵥ η) ⬝ᵥ (Qᵀ *ᵥ η)) * ((J *ᵥ η) ⬝ᵥ (J *ᵥ η)) := by
    simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ (Qᵀ *ᵥ η) (J *ᵥ η)
  have h0 : 0 ≤ η ⬝ᵥ η := sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hq : 0 ≤ (Qᵀ *ᵥ η) ⬝ᵥ (Qᵀ *ᵥ η) := sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hJη := mul_le_mul_of_nonneg_left (hJ η) hq
  rw [← e] at cs
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    have hη : η = 0 := dotProduct_self_eq_zero.1 h.symm
    simp [hη]
  · nlinarith

/-- **A tower of steps with bounded right inverses bounds the transposed constraint from below**:
if every step `q j`, `j < k`, satisfies `‖η‖² ≤ C ‖q_jᵀ η‖²`, then on the coarsest fields
`‖η‖² ≤ C^k ‖Q_kᵀ η‖²`, `Q_k = q_{k-1} ⋯ q_0` the composed constraint. -/
theorem dotProduct_self_le_pow_mul_transpose_towerConstraint_mulVec {C : ℝ} (hC : 0 ≤ C)
    {Y : ℕ → Type u} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ) (k : ℕ)
    (h : ∀ j < k, ∀ η : Y (j + 1) → ℝ, η ⬝ᵥ η ≤ C * (((q j)ᵀ *ᵥ η) ⬝ᵥ ((q j)ᵀ *ᵥ η)))
    (η : Y k → ℝ) :
    η ⬝ᵥ η ≤ C ^ k * (((towerConstraint q k)ᵀ *ᵥ η) ⬝ᵥ ((towerConstraint q k)ᵀ *ᵥ η)) := by
  induction k with
  | zero =>
    rw [towerConstraint_zero, transpose_one, one_mulVec, pow_zero, one_mul]
  | succ k ih =>
    rw [towerConstraint_succ', transpose_mul, ← mulVec_mulVec]
    have h1 := h k (Nat.lt_succ_self k) η
    have h2 := ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)) ((q k)ᵀ *ᵥ η)
    have hT : 0 ≤ ((towerConstraint q k)ᵀ *ᵥ ((q k)ᵀ *ᵥ η)) ⬝ᵥ
        ((towerConstraint q k)ᵀ *ᵥ ((q k)ᵀ *ᵥ η)) := sum_nonneg fun i _ ↦ mul_self_nonneg _
    calc η ⬝ᵥ η ≤ C * (((q k)ᵀ *ᵥ η) ⬝ᵥ ((q k)ᵀ *ᵥ η)) := h1
      _ ≤ C * (C ^ k * (((towerConstraint q k)ᵀ *ᵥ ((q k)ᵀ *ᵥ η)) ⬝ᵥ
          ((towerConstraint q k)ᵀ *ᵥ ((q k)ᵀ *ᵥ η)))) := mul_le_mul_of_nonneg_left h2 hC
      _ = C ^ (k + 1) * (((towerConstraint q k)ᵀ *ᵥ ((q k)ᵀ *ᵥ η)) ⬝ᵥ
          ((towerConstraint q k)ᵀ *ᵥ ((q k)ᵀ *ᵥ η))) := by ring

end Matrix

/-! ### Axiom guards -/

/-- info:
'Matrix.dotProduct_self_le_pow_mul_towerConstraint' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.dotProduct_self_le_pow_mul_towerConstraint

/-- info:
'Matrix.div_pow_mul_dotProduct_self_le_dotProduct_towerSlice' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.div_pow_mul_dotProduct_self_le_dotProduct_towerSlice

/-- info:
'Matrix.dotProduct_self_le_mul_transpose_mulVec_of_mul_eq_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.dotProduct_self_le_mul_transpose_mulVec_of_mul_eq_one

/-- info:
'Matrix.dotProduct_self_le_pow_mul_transpose_towerConstraint_mulVec' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.dotProduct_self_le_pow_mul_transpose_towerConstraint_mulVec
