/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TowerPositive
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizerEnergy
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizerCoercive

/-!
# Upper bounds of the marginal precision

For a positive definite `P` and a surjective `Q`, the marginal precision `M(P, Q)` is the least
energy of the fibre, `⟨Q x, M (Q x)⟩ ≤ ⟨x, P x⟩` for every `x`
(`Matrix.dotProduct_marginalPrecision_mulVec_le`). So every right inverse `R` of `Q` bounds it,
`⟨y, M y⟩ ≤ ⟨R y, P (R y)⟩` (`Matrix.dotProduct_marginalPrecision_mulVec_le_of_mul_eq_one`), and
with `⟨x, P x⟩ ≤ c ‖x‖²` and `‖R y‖² ≤ ρ ‖y‖²`, `⟨y, M y⟩ ≤ c ρ ‖y‖²`
(`Matrix.dotProduct_marginalPrecision_mulVec_le_mul_of_mul_eq_one`). For `F` with
`‖F v‖² ≤ c' ‖v‖²`, a bound `⟨y, S y⟩ ≤ μ ‖y‖²` of a symmetric `S`, `μ ≥ 0`, gives
`Fᵀ S F ≤ μ c'` in the Loewner order (`Matrix.transpose_mul_mul_le_smul_one_of_dotProduct_le`):
an upper bound `γ₁` of the compressed δ-precision `C* Δ C` of T. Bałaban, CMP 102 (1985), 255,
(63), from a bound of the form, a right inverse of the constraint and a bound of `C`.
-/

@[expose] public section

open scoped MatrixOrder

namespace Matrix

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **The marginal precision is the least energy of the fibre**: for `P` positive definite and
`Q Qᵀ` invertible, `⟨Q x, M(P, Q) (Q x)⟩ ≤ ⟨x, P x⟩` for every `x`. -/
theorem dotProduct_marginalPrecision_mulVec_le {P : Matrix n n ℝ} (hP : P.PosDef)
    {Q : Matrix m n ℝ} (hQ : IsUnit (Q * Qᵀ).det) (x : n → ℝ) :
    (Q *ᵥ x) ⬝ᵥ (marginalPrecision P Q *ᵥ (Q *ᵥ x)) ≤ x ⬝ᵥ (P *ᵥ x) := by
  have hpos : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (P *ᵥ x) := fun x hx ↦ by
    simpa only [star_trivial] using hP.dotProduct_mulVec_pos hx
  have hC := isUnit_det_compression_of_forall_pos hQ fun x _ hx ↦ hpos x hx
  rw [marginalPrecision_eq_inv hP.det_pos.ne'.isUnit hQ hC]
  have h1 := hP.posSemidef.re_dotProduct_mulVec_constrainedMinimizer_inv_le Q
    (b := Q *ᵥ x) (y := x) rfl
  rw [hP.isHermitian.dotProduct_mulVec_constrainedMinimizer_inv Q] at h1
  simpa only [RCLike.re_to_real, star_trivial, conjTranspose_eq_transpose_of_trivial] using h1

/-- **A right inverse bounds the marginal precision**: for `P` positive definite and `Q R = 1`,
`⟨y, M(P, Q) y⟩ ≤ ⟨R y, P (R y)⟩` for every `y`. -/
theorem dotProduct_marginalPrecision_mulVec_le_of_mul_eq_one {P : Matrix n n ℝ} (hP : P.PosDef)
    {Q : Matrix m n ℝ} {R : Matrix n m ℝ} (hQR : Q * R = 1) (y : m → ℝ) :
    y ⬝ᵥ (marginalPrecision P Q *ᵥ y) ≤ (R *ᵥ y) ⬝ᵥ (P *ᵥ (R *ᵥ y)) := by
  have hQ : IsUnit (Q * Qᵀ).det := by
    have h := PosDef.mul_conjTranspose_self Q (injective_vecMul_of_mul_eq_one hQR)
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.det_pos.ne'.isUnit
  have hQy : Q *ᵥ (R *ᵥ y) = y := by rw [mulVec_mulVec, hQR, one_mulVec]
  have h := dotProduct_marginalPrecision_mulVec_le hP hQ (R *ᵥ y)
  rwa [hQy] at h

/-- **The upper bound of the marginal precision from a bound of the form and a right inverse**:
for `P` positive definite with `⟨x, P x⟩ ≤ c ‖x‖²`, `c ≥ 0`, and `Q R = 1` with
`‖R y‖² ≤ ρ ‖y‖²`, `⟨y, M(P, Q) y⟩ ≤ c ρ ‖y‖²`. -/
theorem dotProduct_marginalPrecision_mulVec_le_mul_of_mul_eq_one {P : Matrix n n ℝ}
    (hP : P.PosDef) {c : ℝ} (hc : 0 ≤ c) (hPc : ∀ x, x ⬝ᵥ (P *ᵥ x) ≤ c * (x ⬝ᵥ x))
    {Q : Matrix m n ℝ} {R : Matrix n m ℝ} (hQR : Q * R = 1) {ρ : ℝ}
    (hR : ∀ y, (R *ᵥ y) ⬝ᵥ (R *ᵥ y) ≤ ρ * (y ⬝ᵥ y)) (y : m → ℝ) :
    y ⬝ᵥ (marginalPrecision P Q *ᵥ y) ≤ c * ρ * (y ⬝ᵥ y) :=
  calc y ⬝ᵥ (marginalPrecision P Q *ᵥ y) ≤ (R *ᵥ y) ⬝ᵥ (P *ᵥ (R *ᵥ y)) :=
        dotProduct_marginalPrecision_mulVec_le_of_mul_eq_one hP hQR y
    _ ≤ c * ((R *ᵥ y) ⬝ᵥ (R *ᵥ y)) := hPc _
    _ ≤ c * (ρ * (y ⬝ᵥ y)) := mul_le_mul_of_nonneg_left (hR y) hc
    _ = c * ρ * (y ⬝ᵥ y) := by ring

omit [DecidableEq n] [Fintype n] [DecidableEq m] in
/-- **A compressed bound in the Loewner order**: for a symmetric `S` with
`⟨y, S y⟩ ≤ μ ‖y‖²`, `μ ≥ 0`, and `F` with `‖F v‖² ≤ c ‖v‖²`, `Fᵀ S F ≤ μ c`. -/
theorem transpose_mul_mul_le_smul_one_of_dotProduct_le {k : Type*} [Fintype k] [DecidableEq k]
    {S : Matrix m m ℝ} (hS : Sᵀ = S) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ y, y ⬝ᵥ (S *ᵥ y) ≤ μ * (y ⬝ᵥ y)) {F : Matrix m k ℝ} {c : ℝ}
    (hF : ∀ v, (F *ᵥ v) ⬝ᵥ (F *ᵥ v) ≤ c * (v ⬝ᵥ v)) :
    Fᵀ * S * F ≤ (μ * c) • (1 : Matrix k k ℝ) := by
  have h1 : ((μ * c) • (1 : Matrix k k ℝ)).IsHermitian := by
    simp [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have h2 : (Fᵀ * S * F).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, hS, Matrix.mul_assoc]
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (h1.sub h2) fun v ↦ ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_transpose_mul_mul_mulVec, sub_nonneg]
  calc (F *ᵥ v) ⬝ᵥ (S *ᵥ (F *ᵥ v)) ≤ μ * ((F *ᵥ v) ⬝ᵥ (F *ᵥ v)) := hμ _
    _ ≤ μ * (c * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left (hF v) hμ0
    _ = μ * c * (v ⬝ᵥ v) := by ring

omit [DecidableEq n] in
/-- **A surjective constraint has a bounded right inverse**: if `Q Qᵀ` is invertible, then
`R = Qᵀ (Q Qᵀ)⁻¹` satisfies `Q R = 1` and `‖R y‖² ≤ ρ ‖y‖²` with `ρ = ∑ᵢⱼ R i j ²`. -/
theorem exists_mul_eq_one_and_dotProduct_mulVec_le {Q : Matrix m n ℝ}
    (hQ : IsUnit (Q * Qᵀ).det) :
    ∃ R : Matrix n m ℝ, ∃ ρ : ℝ, Q * R = 1 ∧ ∀ y, (R *ᵥ y) ⬝ᵥ (R *ᵥ y) ≤ ρ * (y ⬝ᵥ y) := by
  refine ⟨Qᵀ * (Q * Qᵀ)⁻¹, ∑ i, ∑ j, (Qᵀ * (Q * Qᵀ)⁻¹) i j ^ 2, ?_, fun y ↦ ?_⟩
  · rw [← Matrix.mul_assoc, mul_nonsing_inv _ hQ]
  · have h : ∀ i, ((Qᵀ * (Q * Qᵀ)⁻¹) *ᵥ y) i ^ 2 ≤
        (∑ j, (Qᵀ * (Q * Qᵀ)⁻¹) i j ^ 2) * (y ⬝ᵥ y) := fun i ↦ by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ (Qᵀ * (Q * Qᵀ)⁻¹) i j) y
      simpa only [mulVec, dotProduct, sq] using h1
    calc ((Qᵀ * (Q * Qᵀ)⁻¹) *ᵥ y) ⬝ᵥ ((Qᵀ * (Q * Qᵀ)⁻¹) *ᵥ y)
        = ∑ i, ((Qᵀ * (Q * Qᵀ)⁻¹) *ᵥ y) i ^ 2 := by simp only [dotProduct, sq]
      _ ≤ ∑ i, (∑ j, (Qᵀ * (Q * Qᵀ)⁻¹) i j ^ 2) * (y ⬝ᵥ y) :=
          Finset.sum_le_sum fun i _ ↦ h i
      _ = (∑ i, ∑ j, (Qᵀ * (Q * Qᵀ)⁻¹) i j ^ 2) * (y ⬝ᵥ y) := by rw [Finset.sum_mul]

end Matrix

/-- info:
'Matrix.dotProduct_marginalPrecision_mulVec_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.dotProduct_marginalPrecision_mulVec_le

/-- info:
'Matrix.dotProduct_marginalPrecision_mulVec_le_of_mul_eq_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.dotProduct_marginalPrecision_mulVec_le_of_mul_eq_one

/-- info:
'Matrix.dotProduct_marginalPrecision_mulVec_le_mul_of_mul_eq_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.dotProduct_marginalPrecision_mulVec_le_mul_of_mul_eq_one

/-- info:
'Matrix.transpose_mul_mul_le_smul_one_of_dotProduct_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.transpose_mul_mul_le_smul_one_of_dotProduct_le

/-- info:
'Matrix.exists_mul_eq_one_and_dotProduct_mulVec_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_mul_eq_one_and_dotProduct_mulVec_le
