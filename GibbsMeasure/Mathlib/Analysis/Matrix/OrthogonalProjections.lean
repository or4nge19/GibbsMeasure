/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Coercive

/-!
# Combinations of mutually orthogonal projections

For a family `Q : κ → Matrix ι ι 𝕜` of mutually orthogonal Hermitian idempotents
(`Q a * Q b = if a = b then Q a else 0`) and coefficients `c : κ → 𝕜`, the matrix `T = ∑ₐ cₐ Qₐ`
is diagonal in the decomposition `f = ∑ₐ Qₐ f (+ remainder)`:

* `star_dotProduct_sum_smul_mulVec`: `⟨f, T f⟩ = ∑ₐ cₐ ‖Qₐ f‖²`;
* `sum_norm_sum_smul_mulVec_sq`: `‖T f‖² = ∑ₐ |cₐ|² ‖Qₐ f‖²`;
* `sum_norm_sum_smul_mulVec_sq_le`: if `|cₐ|² ≤ b Re cₐ` for every `a`, then
  `‖T f‖² ≤ b Re ⟨f, T f⟩`.
* `sum_smul_mul_sum_smul`: `(∑ₐ cₐ Qₐ) (∑ₐ dₐ Qₐ) = ∑ₐ cₐ dₐ Qₐ`.

Searched (pin `d13f23b7`): `Mathlib/Analysis/InnerProductSpace/Projection`, `Matrix.IsHermitian`,
`IsIdempotentElem`: no statement for finite combinations of orthogonal matrix projections.
-/

@[expose] public section

open Finset RCLike

namespace Matrix

variable {ι κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [RCLike 𝕜]
  {Q : κ → Matrix ι ι 𝕜}

omit [DecidableEq ι] in
theorem star_dotProduct_mulVec_eq_of_isHermitian_of_mul_self {P : Matrix ι ι 𝕜}
    (hP : P.IsHermitian) (hPP : P * P = P) (f : ι → 𝕜) :
    star f ⬝ᵥ (P *ᵥ f) = ((∑ i, ‖(P *ᵥ f) i‖ ^ 2 : ℝ) : 𝕜) := by
  have h : P = Pᴴ * P := by rw [hP.eq, hPP]
  calc star f ⬝ᵥ (P *ᵥ f) = star f ⬝ᵥ ((Pᴴ * P) *ᵥ f) := by rw [← h]
    _ = star (P *ᵥ f) ⬝ᵥ (P *ᵥ f) := by
        rw [← mulVec_mulVec, star_dotProduct_conjTranspose_mulVec]
    _ = _ := star_dotProduct_self_eq _

omit [DecidableEq ι] [DecidableEq κ] in
/-- `⟨f, (∑ₐ cₐ Qₐ) f⟩ = ∑ₐ cₐ ‖Qₐ f‖²` for Hermitian idempotents `Qₐ`. -/
theorem star_dotProduct_sum_smul_mulVec (hQ : ∀ a, (Q a).IsHermitian)
    (hQQ : ∀ a, Q a * Q a = Q a) (c : κ → 𝕜) (f : ι → 𝕜) :
    star f ⬝ᵥ ((∑ a, c a • Q a) *ᵥ f) = ∑ a, c a * ((∑ i, ‖(Q a *ᵥ f) i‖ ^ 2 : ℝ) : 𝕜) := by
  rw [sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul,
    star_dotProduct_mulVec_eq_of_isHermitian_of_mul_self (hQ a) (hQQ a)]

omit [DecidableEq ι] in
/-- **Pythagoras** for a combination of mutually orthogonal Hermitian idempotents:
`‖(∑ₐ cₐ Qₐ) f‖² = ∑ₐ |cₐ|² ‖Qₐ f‖²`. -/
theorem sum_norm_sum_smul_mulVec_sq (hQ : ∀ a, (Q a).IsHermitian)
    (hQQ : ∀ a b, Q a * Q b = if a = b then Q a else 0) (c : κ → 𝕜) (f : ι → 𝕜) :
    ∑ i, ‖((∑ a, c a • Q a) *ᵥ f) i‖ ^ 2 =
      ∑ a, ‖c a‖ ^ 2 * ∑ i, ‖(Q a *ᵥ f) i‖ ^ 2 := by
  set T := ∑ a, c a • Q a
  have hT : Tᴴ * T = ∑ a, ((‖c a‖ ^ 2 : ℝ) : 𝕜) • Q a := by
    simp only [T, conjTranspose_sum, conjTranspose_smul, (hQ _).eq, Finset.sum_mul,
      Finset.mul_sum, smul_mul_smul_comm, hQQ, smul_ite, smul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_ite_eq, ite_eq_left (mem_univ a)]
    congr 1
    rw [RCLike.star_def, RCLike.conj_mul]
    norm_cast
  have h := congrArg RCLike.re (star_dotProduct_sum_smul_mulVec hQ (fun a ↦ by
    simpa using hQQ a a) (fun a ↦ ((‖c a‖ ^ 2 : ℝ) : 𝕜)) f)
  rw [← hT, ← mulVec_mulVec, star_dotProduct_conjTranspose_mulVec, re_star_dotProduct_self]
    at h
  rw [h, map_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← RCLike.ofReal_mul, RCLike.ofReal_re]

omit [DecidableEq ι] in
/-- **A combination with coefficients in the disk `|z|² ≤ b Re z`** satisfies
`‖T f‖² ≤ b Re ⟨f, T f⟩`. -/
theorem sum_norm_sum_smul_mulVec_sq_le (hQ : ∀ a, (Q a).IsHermitian)
    (hQQ : ∀ a b, Q a * Q b = if a = b then Q a else 0) {c : κ → 𝕜} {b : ℝ}
    (hc : ∀ a, ‖c a‖ ^ 2 ≤ b * re (c a)) (f : ι → 𝕜) :
    ∑ i, ‖((∑ a, c a • Q a) *ᵥ f) i‖ ^ 2 ≤ b * re (star f ⬝ᵥ ((∑ a, c a • Q a) *ᵥ f)) := by
  rw [sum_norm_sum_smul_mulVec_sq hQ hQQ, star_dotProduct_sum_smul_mulVec hQ (fun a ↦ by
    simpa using hQQ a a), map_sum, mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  have hS0 : 0 ≤ ∑ i, ‖(Q a *ᵥ f) i‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  rw [re_mul_ofReal]
  calc ‖c a‖ ^ 2 * ∑ i, ‖(Q a *ᵥ f) i‖ ^ 2 ≤ b * re (c a) * ∑ i, ‖(Q a *ᵥ f) i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hc a) hS0
    _ = b * (re (c a) * ∑ i, ‖(Q a *ᵥ f) i‖ ^ 2) := by ring

omit [DecidableEq ι] in
/-- **Functional calculus of mutually orthogonal idempotents**:
`(∑ₐ cₐ Qₐ) (∑ₐ dₐ Qₐ) = ∑ₐ cₐ dₐ Qₐ`. -/
theorem sum_smul_mul_sum_smul (hQQ : ∀ a b, Q a * Q b = if a = b then Q a else 0)
    (c d : κ → 𝕜) : (∑ a, c a • Q a) * (∑ a, d a • Q a) = ∑ a, (c a * d a) • Q a := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, hQQ, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Matrix
