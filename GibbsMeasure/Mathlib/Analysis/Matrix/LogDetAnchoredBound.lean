/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.LogDetAnchored
public import GibbsMeasure.Mathlib.Analysis.Matrix.SchurTest

/-!
# The upper bound `γ₁` of (63) from the weighted block row bound

T. Bałaban, CMP 102 (1985), 255, (63) holds for every upper bound `γ₁` of the positive operator.
The weighted block row bound of the operator itself, `∑_{y'} w(y, y') |X|(y, y') ≤ B` with weights
`w ≥ 1`, gives one, and with it the anchored form of the series:

* `Matrix.IsHermitian.le_smul_one_of_sum_norm_le`: a Hermitian matrix whose absolute row sums are
  at most `B` is at most `B` in the Loewner order (the Schur test at an eigenvector);
* `Matrix.IsHermitian.le_smul_one_of_sum_mul_blockMajorant_le`: the same from the weighted block
  row bound;
* `Matrix.sum_mul_blockMajorant_smul_le_half`: then `K = (2B)⁻¹ X` has the weighted block row
  bound `1/2`;
* `Matrix.PosDef.neg_half_log_det_eq_sub_half_re_sum_anchoredTraceLog_of_blockMajorant_le`:
  (63) with the anchored series at `γ₁ = B`, no other hypothesis on `γ₁`;
* `Matrix.PosDef.half_log_det_sub_half_log_det_eq_sub_half_re_sum_anchoredTraceLog_of_le`: (61)
  with (63) for two matrices with a common weighted block row bound `B`;
* `Matrix.blockMajorant_le_hypotheses_fin_two`: the hypotheses at `X = diag (1, 2)`, `B = 2`.
-/

@[expose] public section

open Finset Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder

namespace Matrix

section Hermitian

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- **A Hermitian matrix is at most its largest absolute row sum**: if `∑_j ‖A i j‖ ≤ B` for every
`i`, then `A ≤ B` in the Loewner order. -/
theorem IsHermitian.le_smul_one_of_sum_norm_le {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {B : ℝ}
    (hB : ∀ i, ∑ j, ‖A i j‖ ≤ B) : A ≤ B • (1 : Matrix ι ι 𝕜) := by
  rw [hA.le_smul_one_iff_eigenvalues_le]
  intro i
  have hB0 : 0 ≤ B := (sum_nonneg fun j _ ↦ norm_nonneg (A i j)).trans (hB i)
  have hcol : ∀ j, ∑ k, ‖A k j‖ ≤ B := fun j ↦
    (sum_congr rfl fun k _ ↦ by rw [← hA.apply j k, norm_star]).trans_le (hB j)
  have hv : ∑ k, ‖(⇑(hA.eigenvectorBasis i) : ι → 𝕜) k‖ ^ 2 = 1 := by
    have h1 := (hA.eigenvectorBasis).orthonormal.1 i
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
    exact h1
  have h := norm_star_dotProduct_mulVec_le_of_row_col_sum_le hB0 hB hcol
    (⇑(hA.eigenvectorBasis i) : ι → 𝕜)
  rw [hv, mul_one, Real.sqrt_mul_self hB0] at h
  rw [hA.eigenvalues_eq i]
  exact (RCLike.re_le_norm _).trans h

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The weighted block row bound bounds a Hermitian matrix**: for blocks `p`, weights `w ≥ 1`
and `∑_{y'} w(y, y') |A|(y, y') ≤ B` for every block `y`, `A ≤ B` in the Loewner order. -/
theorem IsHermitian.le_smul_one_of_sum_mul_blockMajorant_le {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) {p : ι → Y} {w : Y → Y → ℝ} (hw : ∀ y y', 1 ≤ w y y') {B : ℝ}
    (hB : ∀ y, ∑ y', w y y' * blockMajorant p p A y y' ≤ B) :
    A ≤ B • (1 : Matrix ι ι 𝕜) := by
  refine hA.le_smul_one_of_sum_norm_le fun a ↦ ?_
  calc ∑ b, ‖A a b‖ = ∑ y', ∑ b ∈ univ.filter (fun b ↦ p b = y'), ‖A a b‖ :=
        (sum_fiberwise _ _ _).symm
    _ ≤ ∑ y', blockMajorant p p A (p a) y' :=
        sum_le_sum fun y' _ ↦ sum_norm_le_blockMajorant p p A rfl y'
    _ ≤ ∑ y', w (p a) y' * blockMajorant p p A (p a) y' := sum_le_sum fun y' _ ↦
        le_mul_of_one_le_left (blockMajorant_nonneg _ _ _ _ _) (hw _ _)
    _ ≤ B := hB (p a)

end Hermitian

variable {m Y : Type*} [Fintype m] [DecidableEq m] [Fintype Y] [DecidableEq Y]

omit [DecidableEq m] in
/-- **The rescaled operator has the weighted block row bound `1/2`**: if
`∑_{y'} w(y, y') |X|(y, y') ≤ B`, `B > 0`, then the same sum for `(2B)⁻¹ X` is at most `1/2`. -/
theorem sum_mul_blockMajorant_smul_le_half {X : Matrix m m ℂ} {p : m → Y} {w : Y → Y → ℝ}
    {B : ℝ} (hB0 : 0 < B) (hB : ∀ y, ∑ y', w y y' * blockMajorant p p X y y' ≤ B) (y : Y) :
    ∑ y', w y y' * blockMajorant p p ((((2 * B)⁻¹ : ℝ) : ℂ) • X) y y' ≤ 1 / 2 := by
  have hc : ‖((((2 * B)⁻¹ : ℝ) : ℂ))‖ = (2 * B)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp only [blockMajorant_smul, hc]
  calc ∑ y', w y y' * ((2 * B)⁻¹ * blockMajorant p p X y y')
      = (2 * B)⁻¹ * ∑ y', w y y' * blockMajorant p p X y y' := by
        rw [mul_sum]
        exact sum_congr rfl fun y' _ ↦ by ring
    _ ≤ (2 * B)⁻¹ * B := mul_le_mul_of_nonneg_left (hB y) (by positivity)
    _ = 1 / 2 := by
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ hB0.ne', mul_one, one_div]

namespace PosDef

/-- **T. Bałaban, CMP 102 (1985), 255, (63), with `γ₁` derived from the weighted block row
bound**: for `X` positive definite of size `N`, blocks `p`, weights `w ≥ 1` and
`∑_{y'} w(y, y') |X|(y, y') ≤ B`, `B > 0`, for every block `y`:
`-½ log det X = ½ ∫₀^{2B} Re Tr (X + x)⁻¹ dx - (N/2) log 2B - ½ Re ∑_y 𝓛_y((2B)⁻¹ X)`. -/
theorem neg_half_log_det_eq_sub_half_re_sum_anchoredTraceLog_of_blockMajorant_le
    {X : Matrix m m ℂ} (hX : X.PosDef) {p : m → Y} {w : Y → Y → ℝ} (hw : ∀ y y', 1 ≤ w y y')
    {B : ℝ} (hB0 : 0 < B) (hB : ∀ y, ∑ y', w y y' * blockMajorant p p X y y' ≤ B) :
    -(1 / 2) * Real.log (RCLike.re X.det) =
      (1 / 2) * (∫ x in (0 : ℝ)..2 * B, RCLike.re (trace ((X + (x : ℂ) • 1)⁻¹))) -
        Fintype.card m / 2 * Real.log (2 * B) -
        (1 / 2) * RCLike.re (∑ y, anchoredTraceLog p ((((2 * B)⁻¹ : ℝ) : ℂ) • X) y) :=
  hX.neg_half_log_det_eq_sub_half_re_sum_anchoredTraceLog
    (hX.isHermitian.le_smul_one_of_sum_mul_blockMajorant_le hw hB) hw
    (sum_mul_blockMajorant_smul_le_half hB0 hB) (by norm_num)

/-- **T. Bałaban, CMP 102 (1985), 255, (61) with (63), `γ₁` derived from a common weighted
block row bound**: for `X`, `X₀` positive definite with `∑_{y'} w(y, y') |X|(y, y') ≤ B` and the
same for `X₀`, `B > 0`, the constants cancel and
`½ log det X₀ - ½ log det X = ½ ∫₀^{2B} Re Tr ((X + x)⁻¹ - (X₀ + x)⁻¹) dx
  - ½ Re ∑_y (𝓛_y((2B)⁻¹ X) - 𝓛_y((2B)⁻¹ X₀))`. -/
theorem half_log_det_sub_half_log_det_eq_sub_half_re_sum_anchoredTraceLog_of_le
    {X X₀ : Matrix m m ℂ} (hX : X.PosDef) (hX₀ : X₀.PosDef) {p : m → Y} {w : Y → Y → ℝ}
    (hw : ∀ y y', 1 ≤ w y y') {B : ℝ} (hB0 : 0 < B)
    (hB : ∀ y, ∑ y', w y y' * blockMajorant p p X y y' ≤ B)
    (hB₀ : ∀ y, ∑ y', w y y' * blockMajorant p p X₀ y y' ≤ B) :
    (1 / 2) * Real.log (RCLike.re X₀.det) - (1 / 2) * Real.log (RCLike.re X.det) =
      (1 / 2) * (∫ x in (0 : ℝ)..2 * B,
          RCLike.re (trace ((X + (x : ℂ) • 1)⁻¹ - (X₀ + (x : ℂ) • 1)⁻¹))) -
        (1 / 2) * RCLike.re (∑ y, (anchoredTraceLog p ((((2 * B)⁻¹ : ℝ) : ℂ) • X) y -
          anchoredTraceLog p ((((2 * B)⁻¹ : ℝ) : ℂ) • X₀) y)) :=
  hX.half_log_det_sub_half_log_det_eq_sub_half_re_sum_anchoredTraceLog hX₀
    (hX.isHermitian.le_smul_one_of_sum_mul_blockMajorant_le hw hB)
    (hX₀.isHermitian.le_smul_one_of_sum_mul_blockMajorant_le hw hB₀) hw
    (sum_mul_blockMajorant_smul_le_half hB0 hB) (sum_mul_blockMajorant_smul_le_half hB0 hB₀)
    (by norm_num)

end PosDef

/-- **Witness of the hypotheses at non-constant data**: `X = diag (1, 2)` over `ℂ` is positive
definite and, with one block and the weight `1`, has the weighted block row bound `B = 2`. -/
theorem blockMajorant_le_hypotheses_fin_two :
    (diagonal fun i : Fin 2 ↦ ((![1, 2] i : ℝ) : ℂ)).PosDef ∧
      ∀ y : Unit, ∑ y' : Unit, (1 : ℝ) * blockMajorant (fun _ : Fin 2 ↦ ()) (fun _ : Fin 2 ↦ ())
        (diagonal fun i : Fin 2 ↦ ((![1, 2] i : ℝ) : ℂ)) y y' ≤ 2 := by
  refine ⟨posDef_diagonal_iff.2 fun i ↦ Complex.zero_lt_real.2 (by fin_cases i <;> norm_num),
    fun y ↦ ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine blockMajorant_le (by norm_num) fun a _ ↦ ?_
  fin_cases a <;> simp [diagonal_apply, Fin.sum_univ_two]

end Matrix

/-- info:
'Matrix.IsHermitian.le_smul_one_of_sum_norm_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.IsHermitian.le_smul_one_of_sum_norm_le

/-- info:
'Matrix.IsHermitian.le_smul_one_of_sum_mul_blockMajorant_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.IsHermitian.le_smul_one_of_sum_mul_blockMajorant_le

/-- info:
'Matrix.sum_mul_blockMajorant_smul_le_half' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_mul_blockMajorant_smul_le_half

/-- info:
'Matrix.PosDef.neg_half_log_det_eq_sub_half_re_sum_anchoredTraceLog_of_blockMajorant_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.neg_half_log_det_eq_sub_half_re_sum_anchoredTraceLog_of_blockMajorant_le

/-- info:
'Matrix.PosDef.half_log_det_sub_half_log_det_eq_sub_half_re_sum_anchoredTraceLog_of_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.half_log_det_sub_half_log_det_eq_sub_half_re_sum_anchoredTraceLog_of_le

/-- info:
'Matrix.blockMajorant_le_hypotheses_fin_two' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.blockMajorant_le_hypotheses_fin_two
