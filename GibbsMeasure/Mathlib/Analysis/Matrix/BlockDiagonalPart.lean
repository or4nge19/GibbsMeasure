/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockMajorant
public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasWeighted

/-!
# The block-diagonal part of a matrix along a predicate

`T_p` keeps the entries `T b b'` with `p b ↔ p b'` (`Π T Π + Π' T Π'`, `Π` the projection on `p`).

* `Matrix.of_iff_mulVec_extend`: `T_p` acts on extensions by zero as the compression `T_{pp}`.
* `Matrix.sum_mul_norm_sq_le_re_star_dotProduct_of_iff_mulVec`: `T_p` keeps lower bounds of `T`.
* `Matrix.blockSchurNorm_of_iff_le`: `𝒩(T_p) ≤ 2 𝒩(T)` for the `ℓ²` block Schur norm.

Host: none (searched pinned Mathlib `Matrix.toBlock`, `Matrix.fromBlocks`, `Matrix.blockDiagonal`).
-/

@[expose] public section

open Finset
open scoped NNReal

namespace Matrix

variable {β 𝕜 : Type*} [Fintype β] [RCLike 𝕜] (p : β → Prop) [DecidablePred p]

/-- **The block-diagonal part acts on an extension by zero as the compression**: for `v` on
`{b // p b}`, `T_p (ext v) = ext (T_{pp} v)`, `ext` the extension by zero. -/
theorem of_iff_mulVec_extend (T : Matrix β β 𝕜) (v : {b // p b} → 𝕜) :
    (of fun b b' ↦ if (p b ↔ p b') then T b b' else 0) *ᵥ
        Function.extend (Subtype.val : {b // p b} → β) v 0 =
      Function.extend (Subtype.val : {b // p b} → β)
        (T.submatrix (Subtype.val : {b // p b} → β) Subtype.val *ᵥ v) 0 := by
  have hz : ∀ (g : {b // p b} → 𝕜) (x : β), ¬ p x →
      Function.extend (Subtype.val : {b // p b} → β) g 0 x = 0 := fun g x hx ↦
    Function.extend_apply' (f := (Subtype.val : {b // p b} → β)) g 0 x
      fun ⟨i, hi⟩ ↦ hx (hi ▸ i.2)
  funext b
  by_cases hb : p b
  · have he : Function.extend (Subtype.val : {b // p b} → β)
        (T.submatrix (Subtype.val : {b // p b} → β) Subtype.val *ᵥ v) 0 b =
        (T *ᵥ Function.extend (Subtype.val : {b // p b} → β) v 0) b := by
      rw [submatrix_mulVec_eq_mulVec_extend Subtype.val_injective]
      exact Subtype.val_injective.extend_apply _ _ (⟨b, hb⟩ : {b // p b})
    rw [he]
    simp only [mulVec, dotProduct, of_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : p x
    · rw [ite_eq_left (iff_of_true hb hx)]
    · rw [hz v x hx, mul_zero, mul_zero]
  · rw [hz _ b hb]
    simp only [mulVec, dotProduct, of_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : p x
    · rw [ite_eq_right fun h ↦ hb (h.2 hx), zero_mul]
    · rw [hz v x hx, mul_zero]

/-- **The form of the block-diagonal part splits along `p`**:
`⟨w, T_p w⟩ = ⟨1_p w, T (1_p w)⟩ + ⟨1_{¬p} w, T (1_{¬p} w)⟩`. -/
theorem star_dotProduct_of_iff_mulVec (T : Matrix β β 𝕜) (w : β → 𝕜) :
    star w ⬝ᵥ ((of fun b b' ↦ if (p b ↔ p b') then T b b' else 0) *ᵥ w) =
      star (fun b ↦ if p b then w b else 0) ⬝ᵥ (T *ᵥ fun b ↦ if p b then w b else 0) +
        star (fun b ↦ if p b then 0 else w b) ⬝ᵥ (T *ᵥ fun b ↦ if p b then 0 else w b) := by
  simp only [dotProduct, mulVec, Pi.star_apply, of_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  by_cases hb : p b <;> by_cases hb' : p b' <;> simp [hb, hb']

/-- **The block-diagonal part keeps a weighted lower bound** `∑ Γ ‖w‖² ≤ Re ⟨w, T w⟩`. -/
theorem sum_mul_norm_sq_le_re_star_dotProduct_of_iff_mulVec {T : Matrix β β 𝕜} {Γ : β → ℝ}
    (hT : ∀ w, ∑ b, Γ b * ‖w b‖ ^ 2 ≤ RCLike.re (star w ⬝ᵥ (T *ᵥ w))) (w : β → 𝕜) :
    ∑ b, Γ b * ‖w b‖ ^ 2 ≤
      RCLike.re (star w ⬝ᵥ ((of fun b b' ↦ if (p b ↔ p b') then T b b' else 0) *ᵥ w)) := by
  have hs : ∑ b, Γ b * ‖w b‖ ^ 2 =
      ∑ b, Γ b * ‖(fun b ↦ if p b then w b else 0) b‖ ^ 2 +
        ∑ b, Γ b * ‖(fun b ↦ if p b then 0 else w b) b‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : p b <;> simp [hb]
  rw [star_dotProduct_of_iff_mulVec, map_add, hs]
  exact add_le_add (hT _) (hT _)

open scoped Matrix.Norms.L2Operator in
/-- **Diagonal contractions do not increase the `ℓ²` block Schur norm**: for `‖d₁‖, ‖d₂‖ ≤ 1`,
`𝒩_w(diag d₁ · A · diag d₂) ≤ 𝒩_w(A)`. -/
theorem blockSchurNorm_diagonal_mul_mul_diagonal_le {m n Y : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Fintype Y] [DecidableEq Y] (w : Y → Y → ℝ≥0) (r : m → Y)
    (q : n → Y) (A : Matrix m n 𝕜) {d₁ : m → 𝕜} {d₂ : n → 𝕜} (h₁ : ‖d₁‖ ≤ 1)
    (h₂ : ‖d₂‖ ≤ 1) :
    blockSchurNorm w r q (diagonal d₁ * A * diagonal d₂) ≤ blockSchurNorm w r q A := by
  refine weightedSchurNorm_mono_of_nnnorm_le fun y y' ↦ nnnorm_le_nnnorm_of_nonneg_of_le
    (show 0 ≤ blockNorm r q (diagonal d₁ * A * diagonal d₂) y y' from norm_nonneg _) ?_
  simp only [of_apply, blockNorm]
  rw [blockIndicator_mul_diagonal, blockIndicator_diagonal_mul]
  calc ‖diagonal d₁ * blockIndicator r q A y y' * diagonal d₂‖
      ≤ ‖diagonal d₁‖ * ‖blockIndicator r q A y y'‖ * ‖diagonal d₂‖ :=
        (l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖blockIndicator r q A y y'‖ * 1 := by
        rw [l2_opNorm_diagonal, l2_opNorm_diagonal]
        exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) h₂ (norm_nonneg _)
          (by positivity)
    _ = ‖blockIndicator r q A y y'‖ := by ring

open scoped Matrix.Norms.L2Operator in
/-- **The block-diagonal part at most doubles the block Schur norm**: `𝒩_w(T_p) ≤ 2 𝒩_w(T)`. -/
theorem blockSchurNorm_of_iff_le [DecidableEq β] {Y : Type*} [Fintype Y] [DecidableEq Y]
    (w : Y → Y → ℝ≥0) (r : β → Y) (T : Matrix β β 𝕜) :
    blockSchurNorm w r r (of fun b b' ↦ if (p b ↔ p b') then T b b' else 0) ≤
      2 * blockSchurNorm w r r T := by
  have hP : ‖(fun b ↦ if p b then (1 : 𝕜) else 0)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b ↦ by split_ifs <;> simp
  have hP' : ‖(fun b ↦ if p b then (0 : 𝕜) else 1)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b ↦ by split_ifs <;> simp
  have he : (of fun b b' ↦ if (p b ↔ p b') then T b b' else 0) =
      diagonal (fun b ↦ if p b then (1 : 𝕜) else 0) * T *
          diagonal (fun b ↦ if p b then (1 : 𝕜) else 0) +
        diagonal (fun b ↦ if p b then (0 : 𝕜) else 1) * T *
          diagonal (fun b ↦ if p b then (0 : 𝕜) else 1) := by
    ext b b'
    by_cases hb : p b <;> by_cases hb' : p b' <;> simp [hb, hb', diagonal_mul, mul_diagonal]
  rw [he, two_mul]
  exact (blockSchurNorm_add_le (fun _ ↦ norm_nonneg _) (fun _ _ ↦ norm_add_le _ _) r r _ _).trans
    (add_le_add (blockSchurNorm_diagonal_mul_mul_diagonal_le w r r T hP hP)
      (blockSchurNorm_diagonal_mul_mul_diagonal_le w r r T hP' hP'))

/-- Diagonal scalings commute with taking the block-diagonal part:
`diag d₁ · T_p · diag d₂ = (diag d₁ · T · diag d₂)_p`. -/
theorem diagonal_mul_of_iff_mul_diagonal [DecidableEq β] (d₁ d₂ : β → 𝕜) (T : Matrix β β 𝕜) :
    diagonal d₁ * (of fun b b' ↦ if (p b ↔ p b') then T b b' else 0) * diagonal d₂ =
      of fun b b' ↦ if (p b ↔ p b') then (diagonal d₁ * T * diagonal d₂) b b' else 0 := by
  ext b b'
  simp only [mul_diagonal, diagonal_mul, of_apply]
  split_ifs <;> simp

end Matrix

/-- info:
'Matrix.of_iff_mulVec_extend'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.of_iff_mulVec_extend

/-- info:
'Matrix.star_dotProduct_of_iff_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.star_dotProduct_of_iff_mulVec

/-- info:
'Matrix.sum_mul_norm_sq_le_re_star_dotProduct_of_iff_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.sum_mul_norm_sq_le_re_star_dotProduct_of_iff_mulVec

/-- info:
'Matrix.blockSchurNorm_diagonal_mul_mul_diagonal_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.blockSchurNorm_diagonal_mul_mul_diagonal_le

/-- info:
'Matrix.blockSchurNorm_of_iff_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.blockSchurNorm_of_iff_le

/-- info:
'Matrix.diagonal_mul_of_iff_mul_diagonal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.diagonal_mul_of_iff_mul_diagonal
