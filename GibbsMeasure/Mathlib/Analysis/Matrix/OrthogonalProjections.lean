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

Pythagoras: `sum_norm_sq_eq_add_of_isHermitian_of_mul_self` (`‖f‖² = ‖P f‖² + ‖f - P f‖²`).
Rows: `sum_norm_apply_sq_eq_re_apply` (`∑_z ‖P y z‖² = Re P y y` for a Hermitian idempotent),
`re_apply_le_of_mul_eq` (a subprojection `Q P = Q` has the smaller diagonal) and
`norm_mulVec_apply_le_of_row_support` (Cauchy–Schwarz on a row supported in `T`).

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

omit [DecidableEq ι] in
/-- **Pythagoras for an orthogonal projection**: `‖f‖² = ‖P f‖² + ‖f - P f‖²`. -/
theorem sum_norm_sq_eq_add_of_isHermitian_of_mul_self {P : Matrix ι ι 𝕜} (hP : P.IsHermitian)
    (hPP : P * P = P) (f : ι → 𝕜) :
    ∑ a, ‖f a‖ ^ 2 = ∑ a, ‖(P *ᵥ f) a‖ ^ 2 + ∑ a, ‖f a - (P *ᵥ f) a‖ ^ 2 := by
  classical
  set Q : Bool → Matrix ι ι 𝕜 := fun b ↦ if b then P else 1 - P
  have hQ : ∀ a, (Q a).IsHermitian := fun a ↦ by
    cases a
    · exact isHermitian_one.sub hP
    · exact hP
  have hQQ : ∀ a b, Q a * Q b = if a = b then Q a else 0 := fun a b ↦ by
    cases a <;> cases b <;> simp [Q, Matrix.sub_mul, Matrix.mul_sub, hPP]
  have h := sum_norm_sum_smul_mulVec_sq hQ hQQ (fun _ ↦ (1 : 𝕜)) f
  have h1 : ∑ a, (1 : 𝕜) • Q a = 1 := by simp [Q]
  rw [h1, one_mulVec] at h
  simp only [norm_one, one_pow, one_mul, Fintype.sum_bool] at h
  rw [h]
  simp only [Q, ite_true, Bool.false_eq_true, ite_false, sub_mulVec, one_mulVec, Pi.sub_apply]

/-! ### Rows of orthogonal projections -/

omit [DecidableEq ι] in
/-- **The diagonal of a Hermitian idempotent is the square norm of its row**:
`∑_z ‖P y z‖² = Re P y y`. -/
theorem sum_norm_apply_sq_eq_re_apply {P : Matrix ι ι 𝕜} (hP : P.IsHermitian) (hPP : P * P = P)
    (y : ι) : ∑ z, ‖P y z‖ ^ 2 = re (P y y) := by
  have h : P y y = ∑ z, P y z * star (P y z) := by
    conv_lhs => rw [← hPP]
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun z _ ↦ ?_
    congr 1
    have := congrFun (congrFun hP.eq z) y
    rw [conjTranspose_apply] at this
    exact this.symm
  rw [h, map_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

omit [DecidableEq ι] in
/-- **A subprojection has a smaller diagonal**: for Hermitian idempotents with `Q P = Q`,
`Re Q y y ≤ Re P y y`. -/
theorem re_apply_le_of_mul_eq {P Q : Matrix ι ι 𝕜} (hP : P.IsHermitian) (hPP : P * P = P)
    (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hQP : Q * P = Q) (y : ι) :
    re (Q y y) ≤ re (P y y) := by
  have hPQ : P * Q = Q := by
    have := congrArg conjTranspose hQP
    rwa [conjTranspose_mul, hP.eq, hQ.eq] at this
  have hRR : (P - Q) * (P - Q) = P - Q := by
    rw [sub_mul, mul_sub, mul_sub, hPP, hPQ, hQP, hQQ]
    abel
  have h := sum_norm_apply_sq_eq_re_apply (hP.sub hQ) hRR y
  have h0 : 0 ≤ ∑ z, ‖(P - Q) y z‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  rw [h, Matrix.sub_apply, map_sub] at h0
  linarith

omit [DecidableEq ι] in
/-- **Cauchy–Schwarz on a row**: if the row `y` of `A` vanishes off `T`, then
`‖(A v) y‖ ≤ (∑_z ‖A y z‖²)^{1/2} (∑_{z ∈ T} ‖v z‖²)^{1/2}`. -/
theorem norm_mulVec_apply_le_of_row_support {A : Matrix ι ι 𝕜} {T : Finset ι} {y : ι}
    (hA : ∀ z ∉ T, A y z = 0) (v : ι → 𝕜) :
    ‖(A *ᵥ v) y‖ ≤ √(∑ z, ‖A y z‖ ^ 2) * √(∑ z ∈ T, ‖v z‖ ^ 2) := by
  have h1 : (A *ᵥ v) y = ∑ z ∈ T, A y z * v z := by
    rw [mulVec, dotProduct]
    exact (sum_subset (subset_univ T) fun z _ hz ↦ by rw [hA z hz, zero_mul]).symm
  rw [h1]
  calc ‖∑ z ∈ T, A y z * v z‖ ≤ ∑ z ∈ T, ‖A y z‖ * ‖v z‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ (norm_mul _ _).le)
    _ ≤ √(∑ z ∈ T, ‖A y z‖ ^ 2) * √(∑ z ∈ T, ‖v z‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(∑ z, ‖A y z‖ ^ 2) * √(∑ z ∈ T, ‖v z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
          (sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)) (Real.sqrt_nonneg _)

end Matrix
