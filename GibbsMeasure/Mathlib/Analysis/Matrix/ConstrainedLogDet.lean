/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TowerPositive
public import GibbsMeasure.Mathlib.Analysis.Matrix.LogDetTraceResolvent
public import GibbsMeasure.Mathlib.Analysis.Matrix.PenaltySchur

/-!
# The δ-function Gaussian normaliser through the resolvent trace; soft below hard constraints

T. Bałaban, CMP 102 (1985), 255, p. 271: the normaliser `Z^{(k)}(Λ, U)` of (61) is the Gaussian
integral `∫ dB δ(Q₁ B) δ_Ax(B) e^{-⟨B, Δ_k B⟩/2}` of CMP 99 (1985), 389, (3.155)–(3.157); the
δ-functions are eliminated by `B = C B̃` (`C` a parametrisation of the kernel of the constraints)
and the Gaussian integral of `C*Δ_k C` is expanded by (63). On the carrier the normaliser is
`Matrix.logConstrainedGaussian Δ Q` (coarea normalisation of `δ`; the stacked constraint
`Q = (Q₁, Ax)` is one surjective `Q`), and for every basis `F` of `ker Q` (the print's `C`):

* `Matrix.logConstrainedGaussian_eq_log_det_transpose_mul_mul`: **the elimination of the
  δ-functions**, `log Z(P, Q) = (n - m)/2 log 2π - ½ log det (Q Qᵀ) + ½ log det (Fᵀ F)
  - ½ log det (Fᵀ P F)`;
* `Matrix.logConstrainedGaussian_eq_integral_add_tsum`: **(63) at the δ-normaliser**, for
  `X = Fᵀ P F` positive definite with `X ≤ γ`: `-½ log det X = ½ ∫₀^{2γ} Tr (X + x)⁻¹ dx
  - (N/2) log 2γ + ∑_{n ≥ 1} (-1)ⁿ/(2n) (2γ)^{-n} Tr Xⁿ`, `N` the number of the variables `B̃`;
  the term of order zero is the constant `-(N/2) log 2γ`, not the operator `-½ C*Δ_k C` of the
  print (`Matrix.PosDef.neg_half_log_det_eq_sub_half_trace_iff`: that form holds exactly when
  `Tr X = N log 2γ`, `Matrix.exists_posDef_not_neg_half_log_det_eq_sub_half_trace`);
* `Matrix.logConstrainedGaussian_sub_eq_integral_add_tsum`: **(61) with (63)**: for two forms and
  two constraints of the same sizes with a common bound `γ` the constants cancel: the difference
  of the normalisers is the difference of the Jacobians of the elimination plus the integral of
  the difference of the resolvent traces and the series of the differences of the traces of the
  powers; `Matrix.towerLogNormaliser_succ_sub_sub_eq_integral_add_tsum`: the same for the
  normalisers of step `j` of two towers (the increments of `Matrix.towerLogNormaliser`);
  `Matrix.towerLogNormaliser_sub_eq_integral_add_tsum`: the two-background increment of the whole
  tower in the regulated form (`Matrix.towerLogNormaliser_sub_eq_regulated`) with (63) at both
  regulated determinants;
* `Matrix.posDef_add_marginalPrecision`: `S + M(A, Q)` is positive definite when the regulated
  form `A + Qᵀ S Q` is; `Matrix.marginalPrecision_eq_inv_sub_smul`: **the print's form**
  `M(A, Q) = (Q (A + b QᵀQ)⁻¹ Qᵀ)⁻¹ - b` (CMP 99 (3.156), `Δ_k = (Q G₁ Q*)⁻¹ - a`) for
  `A + b QᵀQ` positive definite; `Matrix.posDef_map_re_add_smul_transpose_mul`: that positivity
  for the real form of a coercive complex matrix;
* `Matrix.re_star_dotProduct_penaltySchur_mulVec_le_marginalPrecision`: **soft below hard**: on
  the real fields, the penalty Schur complement of a complex positive semidefinite `D` along a
  real average `q` (the soft block-spin step) is at most the marginal precision of the real form
  of `D` along `q` (the δ-precision, the print's `Δ_k = (Q G₁ Q*)⁻¹ - a`,
  `G₁ = (D + a Q*Q)⁻¹`, CMP 99 (3.156); `Matrix.inv_mul_inv_add_smul_mul_conjTranspose_eq`): the
  penalised energy of the constrained minimiser `x`, `q x = y`, is its energy `⟨x, (Re D) x⟩`;
  `Matrix.mul_dotProduct_le_marginalPrecision_of_penaltySchur`: so a lower bound of the soft step
  is a lower bound of the δ-precision;
* `Matrix.posDef_transpose_mul_mul_of_mul_dotProduct_le`: a lower bound `μ ‖y‖² ≤ ⟨y, P y⟩`,
  `μ > 0`, makes `Fᵀ P F` positive definite for every `F` of full column rank (the print's
  `C*Δ_k C ≥ γ₀`); `Matrix.IsHermitian.le_sum_abs_eigenvalues_smul_one`: every Hermitian matrix
  has an upper bound `γ` in the Loewner order.

The carrier's `Matrix.det_compression_kernelProj_mul`, `Matrix.PosDef.neg_half_log_det_eq`,
`Matrix.PosDef.half_log_det_sub_half_log_det_eq`, `Matrix.exists_dotProduct_marginalPrecision`
and `Matrix.isLeast_re_star_dotProduct_penaltySchur_mulVec` are consumed. Mathlib at the pin and
on master has no constrained Gaussian normaliser, marginal precision or penalty Schur complement.
-/

@[expose] public section

open Finset Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder

namespace Matrix

/-! ### The δ-function normaliser in the variables of the kernel -/

section Normaliser

variable {n m k : Type*} [Fintype n] [Fintype m] [Fintype k] [DecidableEq n] [DecidableEq m]
  [DecidableEq k]

/-- **The elimination of the δ-functions** (T. Bałaban, CMP 102 (1985), 255, p. 271: `A = C Ã`):
for a surjective constraint `Q`, a basis `F` of `ker Q` (`Q F = 0`, `Fᵀ F` invertible,
`k ⊕ m ≃ n`) and a form `P` with `Fᵀ P F` nondegenerate,
`log Z(P, Q) = (n - m)/2 log 2π - ½ log det (Q Qᵀ) + ½ log det (Fᵀ F) - ½ log det (Fᵀ P F)`. -/
theorem logConstrainedGaussian_eq_log_det_transpose_mul_mul (e : k ⊕ m ≃ n)
    {Q : Matrix m n ℝ} {F : Matrix n k ℝ} (hQF : Q * F = 0) (hF : IsUnit (Fᵀ * F).det)
    (hQ : IsUnit (Q * Qᵀ).det) {P : Matrix n n ℝ} (hP : (Fᵀ * P * F).det ≠ 0) :
    logConstrainedGaussian P Q =
      ((Fintype.card n : ℝ) - Fintype.card m) / 2 * Real.log (2 * Real.pi) -
        Real.log (Q * Qᵀ).det / 2 + Real.log (Fᵀ * F).det / 2 -
          Real.log (Fᵀ * P * F).det / 2 := by
  have h := det_compression_kernelProj_mul e hQF hQ P
  have hC : (compression (kernelProj Q) P).det ≠ 0 := fun h0 ↦ hP (by rw [← h, h0, zero_mul])
  have hlog := congrArg Real.log h
  rw [Real.log_mul hC hF.ne_zero] at hlog
  rw [logConstrainedGaussian]
  linear_combination (-1 / 2 : ℝ) * hlog

/-- **T. Bałaban, CMP 102 (1985), 255, (63), at the δ-function normaliser** `Z(P, Q)`
(`Matrix.logConstrainedGaussian`; CMP 99 (1985), 389, (3.155)–(3.157)): for a basis `F` of
`ker Q` (the print's `C`), `X = Fᵀ P F` positive definite and `X ≤ γ` (the print's `γ₁`),
`log Z(P, Q) = (n - m)/2 log 2π - ½ log det (Q Qᵀ) + ½ log det (Fᵀ F)
  + ½ ∫₀^{2γ} Tr (X + x)⁻¹ dx - (N/2) log 2γ
  + ∑_{j ≥ 0} (-1)^{j+1} / (2 (j + 1)) (2γ)^{-(j+1)} Tr X^{j+1}`, `N = card k`: the term of order
zero is the constant `-(N/2) log 2γ`. -/
theorem logConstrainedGaussian_eq_integral_add_tsum (e : k ⊕ m ≃ n) {Q : Matrix m n ℝ}
    {F : Matrix n k ℝ} (hQF : Q * F = 0) (hF : IsUnit (Fᵀ * F).det)
    (hQ : IsUnit (Q * Qᵀ).det) {P : Matrix n n ℝ} {γ : ℝ} (hX : (Fᵀ * P * F).PosDef)
    (hγ : Fᵀ * P * F ≤ γ • (1 : Matrix k k ℝ)) :
    logConstrainedGaussian P Q =
      ((Fintype.card n : ℝ) - Fintype.card m) / 2 * Real.log (2 * Real.pi) -
        Real.log (Q * Qᵀ).det / 2 + Real.log (Fᵀ * F).det / 2 +
        ((1 / 2) * (∫ x in (0 : ℝ)..2 * γ, trace ((Fᵀ * P * F + x • (1 : Matrix k k ℝ))⁻¹)) -
          Fintype.card k / 2 * Real.log (2 * γ) +
          ∑' j : ℕ, (-1) ^ (j + 1) / (2 * ((j : ℝ) + 1)) * (2 * γ)⁻¹ ^ (j + 1) *
            trace ((Fᵀ * P * F) ^ (j + 1))) := by
  have h : -(1 / 2) * Real.log (Fᵀ * P * F).det =
      (1 / 2) * (∫ x in (0 : ℝ)..2 * γ, trace ((Fᵀ * P * F + x • (1 : Matrix k k ℝ))⁻¹)) -
        Fintype.card k / 2 * Real.log (2 * γ) +
        ∑' j : ℕ, (-1) ^ (j + 1) / (2 * ((j : ℝ) + 1)) * (2 * γ)⁻¹ ^ (j + 1) *
          trace ((Fᵀ * P * F) ^ (j + 1)) :=
    hX.neg_half_log_det_eq hγ
  rw [logConstrainedGaussian_eq_log_det_transpose_mul_mul e hQF hF hQ hX.det_pos.ne']
  linear_combination h

/-- **T. Bałaban, CMP 102 (1985), 255, (61) with (63), at the δ-function normalisers**: for two
forms `P`, `P₀`, two surjective constraints `Q`, `Q₀` of the same sizes, bases `F`, `F₀` of their
kernels and `X = Fᵀ P F`, `X₀ = F₀ᵀ P₀ F₀` positive definite with the common bound `γ`, the
constants `(n - m)/2 log 2π` and `(N/2) log 2γ` cancel: `log Z(P, Q) - log Z(P₀, Q₀)` is the
difference of the Jacobians of the elimination,
`(-½ log det (Q Qᵀ) + ½ log det (Fᵀ F)) - (-½ log det (Q₀ Q₀ᵀ) + ½ log det (F₀ᵀ F₀))`, plus
`½ ∫₀^{2γ} Tr ((X + x)⁻¹ - (X₀ + x)⁻¹) dx
  + ∑_{j ≥ 0} (-1)^{j+1} / (2 (j + 1)) (2γ)^{-(j+1)} Tr (X^{j+1} - X₀^{j+1})`. -/
theorem logConstrainedGaussian_sub_eq_integral_add_tsum (e : k ⊕ m ≃ n) {Q Q₀ : Matrix m n ℝ}
    {F F₀ : Matrix n k ℝ} (hQF : Q * F = 0) (hQF₀ : Q₀ * F₀ = 0) (hF : IsUnit (Fᵀ * F).det)
    (hF₀ : IsUnit (F₀ᵀ * F₀).det) (hQ : IsUnit (Q * Qᵀ).det) (hQ₀ : IsUnit (Q₀ * Q₀ᵀ).det)
    {P P₀ : Matrix n n ℝ} {γ : ℝ} (hX : (Fᵀ * P * F).PosDef) (hX₀ : (F₀ᵀ * P₀ * F₀).PosDef)
    (hγ : Fᵀ * P * F ≤ γ • (1 : Matrix k k ℝ)) (hγ₀ : F₀ᵀ * P₀ * F₀ ≤ γ • (1 : Matrix k k ℝ)) :
    logConstrainedGaussian P Q - logConstrainedGaussian P₀ Q₀ =
      (-(Real.log (Q * Qᵀ).det / 2) + Real.log (Fᵀ * F).det / 2) -
          (-(Real.log (Q₀ * Q₀ᵀ).det / 2) + Real.log (F₀ᵀ * F₀).det / 2) +
        ((1 / 2) * (∫ x in (0 : ℝ)..2 * γ, trace ((Fᵀ * P * F + x • (1 : Matrix k k ℝ))⁻¹ -
            (F₀ᵀ * P₀ * F₀ + x • (1 : Matrix k k ℝ))⁻¹)) +
          ∑' j : ℕ, (-1) ^ (j + 1) / (2 * ((j : ℝ) + 1)) * (2 * γ)⁻¹ ^ (j + 1) *
            trace ((Fᵀ * P * F) ^ (j + 1) - (F₀ᵀ * P₀ * F₀) ^ (j + 1))) := by
  have h : (1 / 2) * Real.log (F₀ᵀ * P₀ * F₀).det - (1 / 2) * Real.log (Fᵀ * P * F).det =
      (1 / 2) * (∫ x in (0 : ℝ)..2 * γ, trace ((Fᵀ * P * F + x • (1 : Matrix k k ℝ))⁻¹ -
          (F₀ᵀ * P₀ * F₀ + x • (1 : Matrix k k ℝ))⁻¹)) +
        ∑' j : ℕ, (-1) ^ (j + 1) / (2 * ((j : ℝ) + 1)) * (2 * γ)⁻¹ ^ (j + 1) *
          trace ((Fᵀ * P * F) ^ (j + 1) - (F₀ᵀ * P₀ * F₀) ^ (j + 1)) :=
    hX.half_log_det_sub_half_log_det_eq hX₀ hγ hγ₀
  rw [logConstrainedGaussian_eq_log_det_transpose_mul_mul e hQF hF hQ hX.det_pos.ne',
    logConstrainedGaussian_eq_log_det_transpose_mul_mul e hQF₀ hF₀ hQ₀ hX₀.det_pos.ne']
  linear_combination h

/-- **The regulated precision is positive**: for `Q` surjective and `A + Qᵀ S Q` positive definite,
`S + M(A, Q) = M(A + Qᵀ S Q, Q)` is positive definite. -/
theorem posDef_add_marginalPrecision {A : Matrix n n ℝ} {Q : Matrix m n ℝ} {S : Matrix m m ℝ}
    (hA : (A + Qᵀ * S * Q).PosDef) (hQ : IsUnit (Q * Qᵀ).det) :
    (S + marginalPrecision A Q).PosDef := by
  rw [add_comm, ← marginalPrecision_add hQ A S]
  exact (posDef_marginalPrecision hA hQ).2

/-- **The δ-precision in the print's form** (T. Bałaban, CMP 99 (1985), 389, (3.156):
`Δ_k = (Q G₁ Q*)⁻¹ - a`, `G₁ = (D + a Q*Q)⁻¹`): for `Q` surjective and `A + b QᵀQ` positive
definite, `M(A, Q) = (Q (A + b QᵀQ)⁻¹ Qᵀ)⁻¹ - b`. -/
theorem marginalPrecision_eq_inv_sub_smul {A : Matrix n n ℝ} {Q : Matrix m n ℝ} {b : ℝ}
    (hA : (A + b • (Qᵀ * Q)).PosDef) (hQ : IsUnit (Q * Qᵀ).det) :
    marginalPrecision A Q = (Q * (A + b • (Qᵀ * Q))⁻¹ * Qᵀ)⁻¹ - b • (1 : Matrix m m ℝ) := by
  have hS : Qᵀ * (b • (1 : Matrix m m ℝ)) * Q = b • (Qᵀ * Q) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have h1 := marginalPrecision_add hQ A (b • (1 : Matrix m m ℝ))
  rw [hS, (posDef_marginalPrecision hA hQ).1] at h1
  rw [h1, add_sub_cancel_right]

omit [DecidableEq n] in
/-- **A uniform lower bound makes the compressed form positive definite** (the print's
`C*Δ_k C ≥ γ₀`): for a symmetric `P` with `μ ‖y‖² ≤ ⟨y, P y⟩`, `μ > 0`, and `F` of full column
rank (`Fᵀ F` invertible), `Fᵀ P F` is positive definite. -/
theorem posDef_transpose_mul_mul_of_mul_dotProduct_le {P : Matrix n n ℝ} (hP : Pᵀ = P) {μ : ℝ}
    (hμ : 0 < μ) (h : ∀ y, μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (P *ᵥ y)) {F : Matrix n k ℝ}
    (hF : IsUnit (Fᵀ * F).det) : (Fᵀ * P * F).PosDef := by
  have hFinj : Function.Injective F.mulVec := fun v w hvw ↦ by
    have h' := congrArg (Fᵀ *ᵥ ·) hvw
    simp only [mulVec_mulVec] at h'
    exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hF)) h'
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, hP, Matrix.mul_assoc]
  · rw [star_trivial, dotProduct_transpose_mul_mul_mulVec]
    have hFv : F *ᵥ v ≠ 0 := fun h0 ↦ hv (hFinj (by rw [h0, mulVec_zero]))
    have hpos : 0 < (F *ᵥ v) ⬝ᵥ (F *ᵥ v) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
        (fun h0 ↦ hFv (dotProduct_self_eq_zero.1 h0.symm))
    exact (mul_pos hμ hpos).trans_le (h _)

end Normaliser

/-- **Every Hermitian matrix is bounded above in the Loewner order**:
`A ≤ (∑ᵢ |λᵢ|) • 1`. -/
theorem IsHermitian.le_sum_abs_eigenvalues_smul_one {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A ≤ (∑ i, |hA.eigenvalues i|) • (1 : Matrix n n 𝕜) :=
  (hA.le_smul_one_iff_eigenvalues_le _).2 fun i ↦ (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (hA.eigenvalues j)) (Finset.mem_univ i))

/-! ### The normalisers of a tower -/

section Tower

universe u v

variable {Y : ℕ → Type u} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] {G : ℕ → Type v}
  [∀ j, Fintype (G j)] [∀ j, DecidableEq (G j)]

/-- **(61) with (63) for the normalisers of one step of two towers**: the normaliser of step `j`
is the increment `towerLogNormaliser q S P (j + 1) - towerLogNormaliser q S P j = log Z(P_j, q_j)`
(CMP 109 (1.3)–(1.4)); for two towers on the same levels, bases `F`, `F₀` of `ker q_j`,
`ker q₀_j` and `X = Fᵀ P_j F`, `X₀ = F₀ᵀ P₀_j F₀` positive definite with the common bound `γ`,
the difference of the two normalisers of step `j` is that of
`Matrix.logConstrainedGaussian_sub_eq_integral_add_tsum`. -/
theorem towerLogNormaliser_succ_sub_sub_eq_integral_add_tsum
    (q q₀ : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ) (S S₀ : ∀ j, Matrix (Y (j + 1)) (Y (j + 1)) ℝ)
    (P P₀ : Matrix (Y 0) (Y 0) ℝ) (j : ℕ) {k : Type*} [Fintype k] [DecidableEq k]
    (e : k ⊕ Y (j + 1) ≃ Y j) {F F₀ : Matrix (Y j) k ℝ} (hQF : q j * F = 0)
    (hQF₀ : q₀ j * F₀ = 0) (hF : IsUnit (Fᵀ * F).det) (hF₀ : IsUnit (F₀ᵀ * F₀).det)
    (hq : IsUnit (q j * (q j)ᵀ).det) (hq₀ : IsUnit (q₀ j * (q₀ j)ᵀ).det) {γ : ℝ}
    (hX : (Fᵀ * towerPrecision q S P j * F).PosDef)
    (hX₀ : (F₀ᵀ * towerPrecision q₀ S₀ P₀ j * F₀).PosDef)
    (hγ : Fᵀ * towerPrecision q S P j * F ≤ γ • (1 : Matrix k k ℝ))
    (hγ₀ : F₀ᵀ * towerPrecision q₀ S₀ P₀ j * F₀ ≤ γ • (1 : Matrix k k ℝ)) :
    (towerLogNormaliser q S P (j + 1) - towerLogNormaliser q S P j) -
        (towerLogNormaliser q₀ S₀ P₀ (j + 1) - towerLogNormaliser q₀ S₀ P₀ j) =
      (-(Real.log (q j * (q j)ᵀ).det / 2) + Real.log (Fᵀ * F).det / 2) -
          (-(Real.log (q₀ j * (q₀ j)ᵀ).det / 2) + Real.log (F₀ᵀ * F₀).det / 2) +
        ((1 / 2) * (∫ x in (0 : ℝ)..2 * γ,
            trace ((Fᵀ * towerPrecision q S P j * F + x • (1 : Matrix k k ℝ))⁻¹ -
              (F₀ᵀ * towerPrecision q₀ S₀ P₀ j * F₀ + x • (1 : Matrix k k ℝ))⁻¹)) +
          ∑' i : ℕ, (-1) ^ (i + 1) / (2 * ((i : ℝ) + 1)) * (2 * γ)⁻¹ ^ (i + 1) *
            trace ((Fᵀ * towerPrecision q S P j * F) ^ (i + 1) -
              (F₀ᵀ * towerPrecision q₀ S₀ P₀ j * F₀) ^ (i + 1))) := by
  simp only [towerLogNormaliser, Finset.sum_range_succ, add_sub_cancel_left]
  exact logConstrainedGaussian_sub_eq_integral_add_tsum e hQF hQF₀ hF hF₀ hq hq₀ hX hX₀ hγ hγ₀

/-- **The two-background increment of the normaliser of a tower with (63) at the regulated
determinants** (`Matrix.towerLogNormaliser_sub_eq_regulated`; T. Bałaban, CMP 102 (1985), 255,
(61) and (63)): under the hypotheses of `Matrix.towerLogNormaliser_sub_eq_regulated`, with the
regulated forms `R = A + σ_Lᵀ σ_L + Q_kᵀ S Q_k`, `R₀` (positive definite, common bound `γ`) and
the regulated block masses `V = S + M(A + σ_Lᵀ σ_L, Q_k)`, `V₀` (positive definite by
`Matrix.posDef_add_marginalPrecision`, common bound `γ'`), the increment of `∑_j log Z^{(j)}` is
`(½ ∫₀^{2γ} Tr ((R + x)⁻¹ - (R₀ + x)⁻¹) dx + ∑_i (-1)^{i+1}/(2(i+1)) (2γ)^{-(i+1)}
  Tr (R^{i+1} - R₀^{i+1})) - (the same at V, V₀, γ') + log |det (σ_L D)| - log |det (τ_L D₀)|`:
the constants cancel. -/
theorem towerLogNormaliser_sub_eq_integral_add_tsum (q q₀ : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    {A A₀ : Matrix (Y 0) (Y 0) ℝ} (hA : Aᵀ = A) (hA₀ : A₀ᵀ = A₀)
    (σ₀ τ₀ : Matrix (G 0) (Y 0) ℝ) (σ τ : ∀ j, Matrix (G (j + 1)) (Y (j + 1)) ℝ) (k : ℕ)
    (hq : ∀ j < k, IsUnit (q j * (q j)ᵀ).det) (hq₀ : ∀ j < k, IsUnit (q₀ j * (q₀ j)ᵀ).det)
    {D D₀ : Matrix (Y 0) (G 0 ⊕ (Σ j : Fin k, G (j + 1))) ℝ} (hAD : A * D = 0)
    (hA₀D₀ : A₀ * D₀ = 0) (hQD : towerConstraint q k * D = 0)
    (hQ₀D₀ : towerConstraint q₀ k * D₀ = 0) (hσD : |(towerSlice q σ₀ σ k * D).det| = 1)
    (hτD₀ : |(towerSlice q₀ τ₀ τ k * D₀).det| = 1)
    (hC : ∀ j < k, IsUnit (compression (kernelProj (q j))
      (towerPrecision q (fun j ↦ (σ j)ᵀ * σ j) (A + σ₀ᵀ * σ₀) j)).det)
    (hC₀ : ∀ j < k, IsUnit (compression (kernelProj (q₀ j))
      (towerPrecision q₀ (fun j ↦ (τ j)ᵀ * τ j) (A₀ + τ₀ᵀ * τ₀) j)).det)
    (σL τL : Matrix (G 0 ⊕ (Σ j : Fin k, G (j + 1))) (Y 0) ℝ) (hσL : IsUnit (σL * D).det)
    (hτL : IsUnit (τL * D₀).det) (S S₀ : Matrix (Y k) (Y k) ℝ) (R R₀ : Matrix (Y 0) (Y 0) ℝ)
    (hR : R = A + σLᵀ * σL + (towerConstraint q k)ᵀ * S * towerConstraint q k)
    (hR₀ : R₀ = A₀ + τLᵀ * τL + (towerConstraint q₀ k)ᵀ * S₀ * towerConstraint q₀ k)
    (V V₀ : Matrix (Y k) (Y k) ℝ)
    (hV : V = S + marginalPrecision (A + σLᵀ * σL) (towerConstraint q k))
    (hV₀ : V₀ = S₀ + marginalPrecision (A₀ + τLᵀ * τL) (towerConstraint q₀ k))
    (hAL : R.PosDef) (hA₀L : R₀.PosDef) {γ γ' : ℝ} (hγ : R ≤ γ • (1 : Matrix (Y 0) (Y 0) ℝ))
    (hγ₀ : R₀ ≤ γ • (1 : Matrix (Y 0) (Y 0) ℝ)) (hγ' : V ≤ γ' • (1 : Matrix (Y k) (Y k) ℝ))
    (hγ'₀ : V₀ ≤ γ' • (1 : Matrix (Y k) (Y k) ℝ)) :
    towerLogNormaliser q (fun j ↦ (σ j)ᵀ * σ j) (A + σ₀ᵀ * σ₀) k -
        towerLogNormaliser q₀ (fun j ↦ (τ j)ᵀ * τ j) (A₀ + τ₀ᵀ * τ₀) k =
      ((1 / 2) * (∫ x in (0 : ℝ)..2 * γ, trace ((R + x • (1 : Matrix (Y 0) (Y 0) ℝ))⁻¹ -
          (R₀ + x • (1 : Matrix (Y 0) (Y 0) ℝ))⁻¹)) +
        ∑' i : ℕ, (-1) ^ (i + 1) / (2 * ((i : ℝ) + 1)) * (2 * γ)⁻¹ ^ (i + 1) *
          trace (R ^ (i + 1) - R₀ ^ (i + 1))) -
      ((1 / 2) * (∫ x in (0 : ℝ)..2 * γ', trace ((V + x • (1 : Matrix (Y k) (Y k) ℝ))⁻¹ -
          (V₀ + x • (1 : Matrix (Y k) (Y k) ℝ))⁻¹)) +
        ∑' i : ℕ, (-1) ^ (i + 1) / (2 * ((i : ℝ) + 1)) * (2 * γ')⁻¹ ^ (i + 1) *
          trace (V ^ (i + 1) - V₀ ^ (i + 1))) +
      (Real.log |(σL * D).det| - Real.log |(τL * D₀).det|) := by
  have hQk := isUnit_det_towerConstraint q k hq
  have hQk₀ := isUnit_det_towerConstraint q₀ k hq₀
  have hVp : V.PosDef := by
    rw [hV]
    exact posDef_add_marginalPrecision (by rw [← hR]; exact hAL) hQk
  have hV₀p : V₀.PosDef := by
    rw [hV₀]
    exact posDef_add_marginalPrecision (by rw [← hR₀]; exact hA₀L) hQk₀
  have h1 : (1 / 2) * Real.log R₀.det - (1 / 2) * Real.log R.det =
      (1 / 2) * (∫ x in (0 : ℝ)..2 * γ, trace ((R + x • (1 : Matrix (Y 0) (Y 0) ℝ))⁻¹ -
          (R₀ + x • (1 : Matrix (Y 0) (Y 0) ℝ))⁻¹)) +
        ∑' i : ℕ, (-1) ^ (i + 1) / (2 * ((i : ℝ) + 1)) * (2 * γ)⁻¹ ^ (i + 1) *
          trace (R ^ (i + 1) - R₀ ^ (i + 1)) :=
    hAL.half_log_det_sub_half_log_det_eq hA₀L hγ hγ₀
  have h2 : (1 / 2) * Real.log V₀.det - (1 / 2) * Real.log V.det =
      (1 / 2) * (∫ x in (0 : ℝ)..2 * γ', trace ((V + x • (1 : Matrix (Y k) (Y k) ℝ))⁻¹ -
          (V₀ + x • (1 : Matrix (Y k) (Y k) ℝ))⁻¹)) +
        ∑' i : ℕ, (-1) ^ (i + 1) / (2 * ((i : ℝ) + 1)) * (2 * γ')⁻¹ ^ (i + 1) *
          trace (V ^ (i + 1) - V₀ ^ (i + 1)) :=
    hVp.half_log_det_sub_half_log_det_eq hV₀p hγ' hγ'₀
  rw [towerLogNormaliser_sub_eq_regulated q q₀ hA hA₀ σ₀ τ₀ σ τ k hq hq₀ hAD hA₀D₀ hQD hQ₀D₀
    hσD hτD₀ hC hC₀ σL τL hσL hτL S S₀ (by rw [← hR]; exact hAL) (by rw [← hR₀]; exact hA₀L),
    ← hR, ← hR₀, ← hV, ← hV₀]
  linear_combination h1 - h2

end Tower

/-! ### Soft below hard: the penalty step is below the δ-precision on the real fields -/

section SoftHard

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
/-- **A real vector in complex coordinates**: `Re ⟨x, D x⟩ = ⟨x, (Re D) x⟩` for every complex
matrix `D` and real `x`, `Re D` the entrywise real part. -/
theorem re_star_dotProduct_mulVec_ofReal (D : Matrix ι ι ℂ) (x : ι → ℝ) :
    RCLike.re (star (fun i ↦ (x i : ℂ)) ⬝ᵥ (D *ᵥ fun i ↦ (x i : ℂ))) =
      x ⬝ᵥ (D.map Complex.re *ᵥ x) := by
  simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, RCLike.star_def, Finset.mul_sum,
    RCLike.re_to_complex, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

omit [DecidableEq ι] in
/-- `Re ⟨x, x⟩ = ⟨x, x⟩` for a real vector in complex coordinates. -/
theorem re_star_dotProduct_ofReal_self (x : ι → ℝ) :
    RCLike.re (star (fun i ↦ (x i : ℂ)) ⬝ᵥ fun i ↦ (x i : ℂ)) = x ⬝ᵥ x := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal,
    RCLike.re_to_complex, Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]

omit [Fintype ι] [DecidableEq ι] in
/-- The entrywise real part of a Hermitian matrix is symmetric. -/
theorem IsHermitian.transpose_map_re {D : Matrix ι ι ℂ} (hD : D.IsHermitian) :
    (D.map Complex.re)ᵀ = D.map Complex.re := by
  ext i j
  rw [transpose_apply, map_apply, map_apply, ← hD.apply i j]
  exact (Complex.conj_re (D j i)).symm

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- A real matrix maps real vectors in complex coordinates to real vectors. -/
theorem map_ofRealHom_mulVec_ofReal (q : Matrix κ ι ℝ) (x : ι → ℝ) :
    q.map Complex.ofRealHom *ᵥ (fun i ↦ (x i : ℂ)) = fun j ↦ ((q *ᵥ x) j : ℂ) := by
  funext j
  simp only [mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sum,
    Complex.ofReal_mul]

/-- **Soft below hard** (the soft block-spin step against the δ-precision, T. Bałaban, CMP 99
(1985), 389, (3.156): `Δ_k = (Q G₁ Q*)⁻¹ - a` with `G₁ = (D + a Q*Q)⁻¹`): on the real fields the
penalty Schur complement `D' = b - b² q (D + b qᴴq)⁻¹ qᴴ` of a complex positive semidefinite `D`
along a real average `q` is at most the marginal precision of the real form `Re D` along `q`,
`Re ⟨y, D' y⟩ ≤ ⟨y, M(Re D, q) y⟩`, for `q` surjective, `Re D` positive on `ker q` and
`D + b qᴴq` invertible: the penalised energy of the constrained minimiser `x`, `q x = y`, is its
energy `⟨x, (Re D) x⟩ = ⟨y, M y⟩`. -/
theorem re_star_dotProduct_penaltySchur_mulVec_le_marginalPrecision {D : Matrix ι ι ℂ}
    (hD : D.PosSemidef) (q : Matrix κ ι ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hF : IsUnit (D + (b : ℂ) • ((q.map Complex.ofRealHom)ᴴ * q.map Complex.ofRealHom)))
    (hq : IsUnit (q * qᵀ).det)
    (hpos : ∀ x, q *ᵥ x = 0 → x ≠ 0 → 0 < x ⬝ᵥ (D.map Complex.re *ᵥ x)) (y : κ → ℝ) :
    RCLike.re (star (fun i ↦ (y i : ℂ)) ⬝ᵥ
        (penaltySchur D (q.map Complex.ofRealHom) b *ᵥ fun i ↦ (y i : ℂ))) ≤
      y ⬝ᵥ (marginalPrecision (D.map Complex.re) q *ᵥ y) := by
  obtain ⟨x, hqx, hx⟩ :=
    exists_dotProduct_marginalPrecision hq hD.isHermitian.transpose_map_re hpos y
  have hPx : q.map Complex.ofRealHom *ᵥ (fun i ↦ (x i : ℂ)) = fun j ↦ (y j : ℂ) := by
    rw [map_ofRealHom_mulVec_ofReal, hqx]
  have hle : RCLike.re (star (fun i ↦ (y i : ℂ)) ⬝ᵥ
      (penaltySchur D (q.map Complex.ofRealHom) b *ᵥ fun i ↦ (y i : ℂ))) ≤
      RCLike.re (star (fun i ↦ (x i : ℂ)) ⬝ᵥ (D *ᵥ fun i ↦ (x i : ℂ))) +
        b * RCLike.re (star ((fun i ↦ (y i : ℂ)) - q.map Complex.ofRealHom *ᵥ
          fun i ↦ (x i : ℂ)) ⬝ᵥ ((fun i ↦ (y i : ℂ)) - q.map Complex.ofRealHom *ᵥ
          fun i ↦ (x i : ℂ))) :=
    (isLeast_re_star_dotProduct_penaltySchur_mulVec hb hD.isHermitian
      (fun z ↦ (RCLike.nonneg_iff.1 (hD.dotProduct_mulVec_nonneg z)).1) hF _).2
        ⟨fun i ↦ (x i : ℂ), rfl⟩
  rw [hPx, sub_self, star_zero, zero_dotProduct, _root_.map_zero, mul_zero, add_zero,
    re_star_dotProduct_mulVec_ofReal D x, hx] at hle
  exact hle

/-- **A lower bound of the soft step is a lower bound of the δ-precision**: for a complex positive
semidefinite `D` with `μ ‖w‖² ≤ Re ⟨w, D w⟩`, `μ > 0`, a surjective real average `q`, `b ≥ 0`
and a lower bound `ν ‖w‖² ≤ Re ⟨w, D' w⟩` of the soft step `D' = penaltySchur D q b`, the
δ-precision of the real form satisfies `ν ‖y‖² ≤ ⟨y, M(Re D, q) y⟩` on the real fields. -/
theorem mul_dotProduct_le_marginalPrecision_of_penaltySchur {D : Matrix ι ι ℂ}
    (hD : D.PosSemidef) (q : Matrix κ ι ℝ) {b μ ν : ℝ} (hb : 0 ≤ b) (hμ : 0 < μ)
    (hDμ : ∀ w, μ * RCLike.re (star w ⬝ᵥ w) ≤ RCLike.re (star w ⬝ᵥ (D *ᵥ w)))
    (hν : ∀ w, ν * RCLike.re (star w ⬝ᵥ w) ≤
      RCLike.re (star w ⬝ᵥ (penaltySchur D (q.map Complex.ofRealHom) b *ᵥ w)))
    (hq : IsUnit (q * qᵀ).det) (y : κ → ℝ) :
    ν * (y ⬝ᵥ y) ≤ y ⬝ᵥ (marginalPrecision (D.map Complex.re) q *ᵥ y) := by
  have hF := isUnit_add_smul_conjTranspose_mul (q.map Complex.ofRealHom) hb hμ hDμ
  have hpos : ∀ x, q *ᵥ x = 0 → x ≠ 0 → 0 < x ⬝ᵥ (D.map Complex.re *ᵥ x) := fun x _ hx ↦ by
    rw [← re_star_dotProduct_mulVec_ofReal]
    refine lt_of_lt_of_le ?_ (hDμ _)
    rw [re_star_dotProduct_ofReal_self]
    exact mul_pos hμ (lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      (fun h0 ↦ hx (dotProduct_self_eq_zero.1 h0.symm)))
  have h1 := hν (fun i ↦ (y i : ℂ))
  rw [re_star_dotProduct_ofReal_self] at h1
  exact h1.trans (re_star_dotProduct_penaltySchur_mulVec_le_marginalPrecision hD q hb hF hq hpos y)

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The regulated real form of a coercive complex matrix is positive definite**: for `D`
Hermitian with `μ ‖w‖² ≤ Re ⟨w, D w⟩`, `μ > 0`, every real `q` and `b ≥ 0`,
`Re D + b qᵀq` is positive definite (the inverse `G₁` of the print's `Δ_k = (Q G₁ Q*)⁻¹ - a`
exists). -/
theorem posDef_map_re_add_smul_transpose_mul {D : Matrix ι ι ℂ} (hD : D.IsHermitian) {μ : ℝ}
    (hμ : 0 < μ) (hDμ : ∀ w, μ * RCLike.re (star w ⬝ᵥ w) ≤ RCLike.re (star w ⬝ᵥ (D *ᵥ w)))
    (q : Matrix κ ι ℝ) {b : ℝ} (hb : 0 ≤ b) : (D.map Complex.re + b • (qᵀ * q)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_smul,
      transpose_mul, transpose_transpose, hD.transpose_map_re]
  · have h1 := hDμ (fun i ↦ (x i : ℂ))
    rw [re_star_dotProduct_ofReal_self, re_star_dotProduct_mulVec_ofReal] at h1
    have h2 : 0 ≤ x ⬝ᵥ ((b • (qᵀ * q)) *ᵥ x) := by
      rw [smul_mulVec, dotProduct_smul, dotProduct_transpose_mul_self_mulVec, smul_eq_mul]
      exact mul_nonneg hb (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      (fun h0 ↦ hx (dotProduct_self_eq_zero.1 h0.symm))
    rw [star_trivial, add_mulVec, dotProduct_add]
    linarith [mul_pos hμ hpos]

end SoftHard

/-! ### Witnesses -/

section Witness

/-- **Witness of the hypotheses of the δ-normaliser identities at non-constant data**: in `ℝ²`
with the constraint `Q = (1 0)`, the basis `F = (0 1)ᵀ` of its kernel and the forms
`P = diag (1, 2)` (not a multiple of `1`) and `P₀ = 1`: `Q F = 0`, `Fᵀ F` and `Q Qᵀ` are
invertible, `Fᵀ P F` and `Fᵀ P₀ F` are positive definite and at most `2`, and `P` has the lower
bound `‖y‖² ≤ ⟨y, P y⟩`. -/
theorem logConstrainedGaussian_hypotheses_fin_two :
    (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) * (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) = 0 ∧
      IsUnit ((!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *
        (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)).det ∧
      IsUnit ((!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) *
        (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ).det ∧
      ((!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * (diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ) *
        (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)).PosDef ∧
      (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * (diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ) *
          (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) ≤ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      ((!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)).PosDef ∧
      (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
          (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) ≤ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      ∀ y : Fin 2 → ℝ,
        1 * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) := by
  have hX : (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *
      (diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ) * (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) =
      (diagonal ![2] : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]
  have hX₀ : (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
      (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hFF : (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) =
      1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hQQ : (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) * (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ =
      1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun y ↦ ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hFF, det_one]
    exact isUnit_one
  · rw [hQQ, det_one]
    exact isUnit_one
  · rw [hX]
    exact posDef_diagonal_iff.2 fun i ↦ by fin_cases i; norm_num
  · rw [hX, Matrix.le_iff, ← diagonal_one, ← diagonal_smul, diagonal_sub]
    exact posSemidef_diagonal_iff.2 fun i ↦ by fin_cases i; norm_num [Pi.smul_apply]
  · rw [hX₀]
    exact PosDef.one
  · rw [hX₀, Matrix.le_iff, ← diagonal_one, ← diagonal_smul, diagonal_sub]
    exact posSemidef_diagonal_iff.2 fun i ↦ by norm_num [Pi.smul_apply]
  · simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_two]
    norm_num
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

/-- **Witness of the hypotheses of
`Matrix.re_star_dotProduct_penaltySchur_mulVec_le_marginalPrecision` at non-constant data**:
`D = diag (1, 2)` in complex coordinates, the sum `q = (1 1)` of two sites and `b = 1`. -/
theorem penaltySchur_le_marginalPrecision_hypotheses_fin_two :
    ((diagonal ![(1 : ℝ), 2]).map Complex.ofRealHom).PosSemidef ∧
      IsUnit ((diagonal ![(1 : ℝ), 2]).map Complex.ofRealHom + ((1 : ℝ) : ℂ) •
        (((!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ).map Complex.ofRealHom)ᴴ *
          (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ).map Complex.ofRealHom)) ∧
      IsUnit ((!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) *
        (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ).det ∧
      ∀ x, (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x = 0 → x ≠ 0 →
        0 < x ⬝ᵥ (((diagonal ![(1 : ℝ), 2]).map Complex.ofRealHom).map Complex.re *ᵥ x) := by
  have hre : ((diagonal ![(1 : ℝ), 2]).map Complex.ofRealHom).map Complex.re =
      diagonal ![1, 2] := by
    ext i j
    simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_re]
  have hPD : ((diagonal ![(1 : ℝ), 2]).map Complex.ofRealHom).PosDef := by
    rw [diagonal_map (_root_.map_zero _)]
    refine posDef_diagonal_iff.2 fun i ↦ ?_
    rw [Complex.ofRealHom_eq_coe, Complex.zero_lt_real]
    fin_cases i <;> norm_num
  have hqq : (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) * (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ =
      diagonal ![2] := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hPD.posSemidef, (hPD.add_posSemidef ((posSemidef_conjTranspose_mul_self _).smul
    (by simp))).isUnit, ?_, fun x _ hx ↦ ?_⟩
  · rw [hqq, det_diagonal]
    norm_num
  · rw [hre]
    have h := (posDef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num :
      (diagonal ![(1 : ℝ), 2]).PosDef).dotProduct_mulVec_pos hx
    rwa [star_trivial] at h

end Witness

end Matrix

/-- info:
'Matrix.marginalPrecision_eq_inv_sub_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.marginalPrecision_eq_inv_sub_smul

/-- info:
'Matrix.posDef_map_re_add_smul_transpose_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.posDef_map_re_add_smul_transpose_mul

/-- info:
'Matrix.logConstrainedGaussian_eq_log_det_transpose_mul_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.logConstrainedGaussian_eq_log_det_transpose_mul_mul

/-- info:
'Matrix.logConstrainedGaussian_eq_integral_add_tsum' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.logConstrainedGaussian_eq_integral_add_tsum

/-- info:
'Matrix.logConstrainedGaussian_sub_eq_integral_add_tsum' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.logConstrainedGaussian_sub_eq_integral_add_tsum

/-- info:
'Matrix.posDef_add_marginalPrecision' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.posDef_add_marginalPrecision

/-- info:
'Matrix.posDef_transpose_mul_mul_of_mul_dotProduct_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.posDef_transpose_mul_mul_of_mul_dotProduct_le

/-- info:
'Matrix.IsHermitian.le_sum_abs_eigenvalues_smul_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.IsHermitian.le_sum_abs_eigenvalues_smul_one

/-- info:
'Matrix.towerLogNormaliser_succ_sub_sub_eq_integral_add_tsum' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.towerLogNormaliser_succ_sub_sub_eq_integral_add_tsum

/-- info:
'Matrix.towerLogNormaliser_sub_eq_integral_add_tsum' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.towerLogNormaliser_sub_eq_integral_add_tsum

/-- info:
'Matrix.re_star_dotProduct_mulVec_ofReal' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_star_dotProduct_mulVec_ofReal

/-- info:
'Matrix.re_star_dotProduct_ofReal_self' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_star_dotProduct_ofReal_self

/-- info:
'Matrix.IsHermitian.transpose_map_re' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.IsHermitian.transpose_map_re

/-- info:
'Matrix.map_ofRealHom_mulVec_ofReal' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.map_ofRealHom_mulVec_ofReal

/-- info:
'Matrix.re_star_dotProduct_penaltySchur_mulVec_le_marginalPrecision' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_star_dotProduct_penaltySchur_mulVec_le_marginalPrecision

/-- info:
'Matrix.mul_dotProduct_le_marginalPrecision_of_penaltySchur' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_dotProduct_le_marginalPrecision_of_penaltySchur

/-- info:
'Matrix.logConstrainedGaussian_hypotheses_fin_two' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.logConstrainedGaussian_hypotheses_fin_two

/-- info:
'Matrix.penaltySchur_le_marginalPrecision_hypotheses_fin_two' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchur_le_marginalPrecision_hypotheses_fin_two
