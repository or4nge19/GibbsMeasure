/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TowerPositive
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.AccretiveInverse

/-!
# The saddle-point determinant of a constrained Gaussian normaliser

For a real form `A` on `ℝ^n` and a surjective constraint `Q : ℝ^n → ℝ^m`, the normaliser of the
Gaussian integral with the δ-constraint (`Matrix.logConstrainedGaussian A Q`) is the determinant
of one matrix on the fields and the Lagrange multipliers of the constraint: the saddle-point
matrix `[[A, Qᵀ], [-Q, 0]]` of the constrained quadratic form (M. Benzi, G. H. Golub, J. Liesen,
*Numerical solution of saddle point problems*, Acta Numer. 14 (2005), 1–137, §3: the block
factorisation through the Schur complement). Its entries are those of `A` and `Q`: no inverse and
no product of rectangular blocks enters, and the regulator `Qᵀ S Q` of the regulated one-shot
form of a Gaussian tower drops out.

* `Matrix.det_fromBlocks_add_mul_mul`: **the saddle determinant does not see a regulator**,
  `det [[A + B S C, B], [-C, 0]] = det [[A, B], [-C, 0]]` over any commutative ring;
  `Matrix.det_fromBlocks_neg_zero`: `det [[A, B], [-C, 0]] = det A · det (C A⁻¹ B)` for `A`
  invertible.
* `Matrix.transpose_fromBlocks_mul_fromBlocks_transpose_neg_zero_mul`: **the saddle-point matrix
  under a change of coordinates** of the fields and of the multipliers: the congruence by the
  block diagonal matrix of `P₀` and `P₁` carries the saddle-point matrix of `(A, Q)` to that of
  `(P₀ᵀ A P₀, P₁ᵀ Q P₀)`, over any commutative ring.
* `Matrix.mul_map_mul_conjTranspose_of_eq_transpose_mul_mul`: **a real congruence in complex
  coordinates**: if `R' = Dᵀ R D` and complex matrices `E`, `V` satisfy `E Dᵀ = V E`, then
  `E R' Eᴴ = V (E R Eᴴ) Vᴴ`.
* `Matrix.det_fromBlocks_transpose_neg_zero`, `Matrix.det_fromBlocks_transpose_neg_zero_pos`:
  for a regulator `S` with `A + Qᵀ S Q` positive definite the saddle determinant of `(A, Q)` is
  `det (A + Qᵀ S Q) · det (Q (A + Qᵀ S Q)⁻¹ Qᵀ)`, positive when `Q` is surjective.
* `Matrix.logConstrainedGaussian_eq_sub_log_det_fromBlocks`: **the constrained normaliser is one
  determinant**, `log Z(A, Q) = (n - m)/2 log 2π - ½ log det [[A, Qᵀ], [-Q, 0]]` (`A` itself need
  not be definite).
* `Matrix.towerLogNormaliser_eq_sub_log_det_fromBlocks`: **the normaliser of a Gaussian tower is
  one determinant** (T. Bałaban, Comm. Math. Phys. 109 (1987), 249, (1.3)–(1.4): `∑_j log Z^{(j)}`),
  `∑_{j<k} log Z^{(j)} = (n_0 - n_k)/2 log 2π - ½ log det [[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]`
  under the hypotheses of `Matrix.towerLogNormaliser_eq_regulated_of_posDef`: the regulated
  vector determinant and the block-mass determinant of that identity are the two factors of the
  saddle determinant; `Matrix.towerLogNormaliser_sub_eq_log_det_fromBlocks`: the increment
  between two backgrounds is `-½` the logarithm of one determinant ratio.
* `Matrix.re_star_dotProduct_fromBlocks_conjTranspose_neg_zero_mulVec`,
  `Matrix.isUnit_det_fromBlocks_conjTranspose_neg_zero`: over `ℂ` the real part of the saddle
  form is that of its corner, and the saddle-point matrix of a strictly accretive corner and a
  surjective constraint is invertible: the saddle matrix is accretive although it is not
  Hermitian when `Q ≠ 0` (`Matrix.eq_zero_of_isHermitian_fromBlocks_conjTranspose_neg_zero`; the
  segment from the identity to an invertible accretive matrix consists of invertible matrices:
  for symbols, `MagneticKernel.isUnit_symbT_segment_one`).
* `Matrix.isUnit_det_fromBlocks_conjTranspose_neg_zero_of_add`: the same invertibility when only
  the augmented corner `A + Qᴴ S Q` is strictly accretive (`Matrix.det_fromBlocks_add_mul_mul`).
  The corner `A` is then strictly accretive on the kernel of `Q` and need not be so elsewhere. The
  converse, that strict accretivity of `A` on the kernel of `Q` alone gives such an `S`, is
  Finsler's lemma for the Hermitian part of `A` and `Qᴴ Q` (P. Finsler, *Über das Vorkommen
  definiter und semidefiniter Formen in Scharen quadratischer Formen*, Comment. Math. Helv. 9
  (1936/37), 188–192); it is not proved here, and the statements below ask for `S`;
  `Matrix.re_star_dotProduct_mulVec_nonneg_of_reindex_eq_fromBlocks`,
  `Matrix.isUnit_of_reindex_eq_fromBlocks_conjTranspose_neg_zero`: accretivity and invertibility
  of a matrix whose relabelling by `e : F ≃ n ⊕ m` is such a saddle-point matrix.

Searched: Mathlib at the pin and on master (`Matrix.det_fromBlocks₁₁`, `det_fromBlocks₂₂`,
`det_fromBlocks_zero₂₁`, `det_fromBlocks_zero₁₂`, `det_fromBlocks_one₁₁`, `det_fromBlocks_one₂₂`:
Schur complements of an invertible block; no statement with a zero corner and opposite
off-diagonal blocks, no constrained normaliser); open Mathlib pull requests (accretive matrices
as a predicate: #46486, not used here; the carrier states accretivity through the quadratic form,
`Matrix.isUnit_det_of_mul_re_le`); the carrier (`Matrix.saddle_iff`, `saddleForm` in
`Analysis/Matrix/SaddlePoint`: the inverse of the saddle system, no determinant;
`Matrix.logConstrainedGaussian_eq_sub_log_det_add_of_posDef`,
`Matrix.marginalPrecision_eq_inv_sub_smul`: the two-determinant form consumed here). For the
augmented and relabelled forms: Mathlib at the pin (`Matrix.det_reindex_self`,
`Matrix.submatrix_mulVec_equiv`, `Matrix.comp_equiv_dotProduct_comp_equiv` used; no saddle-point
statement); the carrier (`Matrix.norm_det_mul_sum_norm_sq_inv_mulVec_of_reindex_eq_fromBlocks`:
a relabelled block diagonal matrix, not a saddle).
-/

@[expose] public section

open Matrix

namespace Matrix

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **The saddle determinant does not see a regulator**: adding a form `B S C` of the constraint
blocks to the corner of `[[A, B], [-C, 0]]` does not change its determinant. -/
theorem det_fromBlocks_add_mul_mul {R : Type*} [CommRing R] (A : Matrix n n R)
    (B : Matrix n m R) (C : Matrix m n R) (S : Matrix m m R) :
    (fromBlocks (A + B * S * C) B (-C) 0).det = (fromBlocks A B (-C) 0).det := by
  have e : fromBlocks (A + B * S * C) B (-C) 0 =
      fromBlocks 1 (-(B * S)) 0 1 * fromBlocks A B (-C) 0 := by
    rw [fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
  rw [e, det_mul, det_fromBlocks_zero₂₁, det_one, det_one, one_mul, one_mul]

/-- **The saddle determinant of an invertible corner**:
`det [[A, B], [-C, 0]] = det A · det (C A⁻¹ B)`. -/
theorem det_fromBlocks_neg_zero {R : Type*} [CommRing R] {A : Matrix n n R}
    (hA : IsUnit A.det) (B : Matrix n m R) (C : Matrix m n R) :
    (fromBlocks A B (-C) 0).det = A.det * (C * A⁻¹ * B).det := by
  let _ : Invertible A := invertibleOfIsUnitDet A hA
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, zero_sub, Matrix.neg_mul, Matrix.neg_mul, neg_neg]

omit [DecidableEq n] [DecidableEq m] in
/-- **The saddle-point matrix under a change of coordinates of the fields and of the
multipliers**: the congruence by the block diagonal matrix of `P₀` and `P₁` carries the
saddle-point matrix `[[A, Qᵀ], [-Q, 0]]` of `(A, Q)` to that of `(P₀ᵀ A P₀, P₁ᵀ Q P₀)`. -/
theorem transpose_fromBlocks_mul_fromBlocks_transpose_neg_zero_mul {R : Type*} [CommRing R]
    (A : Matrix n n R) (Q : Matrix m n R) (P₀ : Matrix n n R) (P₁ : Matrix m m R) :
    (fromBlocks P₀ 0 0 P₁)ᵀ * fromBlocks A Qᵀ (-Q) 0 * fromBlocks P₀ 0 0 P₁ =
      fromBlocks (P₀ᵀ * A * P₀) (P₁ᵀ * Q * P₀)ᵀ (-(P₁ᵀ * Q * P₀)) 0 := by
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul, neg_zero, add_zero, zero_add,
    transpose_mul, transpose_transpose, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- **A real congruence in complex coordinates that intertwine the transposed change of
coordinates**: if `R' = Dᵀ R D` for real matrices and a complex matrix `E` satisfies
`E Dᵀ = V E` for a complex matrix `V`, then `E R' Eᴴ = V (E R Eᴴ) Vᴴ`. For `V` diagonal with the
entries `v`, the congruence multiplies the entry `(x, y)` of `E R Eᴴ` by `v x * star (v y)`. No
orthogonality of `D` and no condition on `V` is asked. -/
theorem mul_map_mul_conjTranspose_of_eq_transpose_mul_mul {I J : Type*} [Fintype I] [Fintype J]
    {R R' D : Matrix I I ℝ} {E : Matrix J I ℂ} {V : Matrix J J ℂ}
    (hR : R' = Dᵀ * R * D) (hE : E * Dᵀ.map (algebraMap ℝ ℂ) = V * E) :
    E * R'.map (algebraMap ℝ ℂ) * Eᴴ = V * (E * R.map (algebraMap ℝ ℂ) * Eᴴ) * Vᴴ := by
  have e : (Dᵀ.map (algebraMap ℝ ℂ))ᴴ = D.map (algebraMap ℝ ℂ) := by
    ext i j
    rw [conjTranspose_apply, map_apply, map_apply, transpose_apply, Complex.coe_algebraMap,
      Complex.star_def, Complex.conj_ofReal]
  have hD : D.map (algebraMap ℝ ℂ) * Eᴴ = Eᴴ * Vᴴ := by
    have h := congrArg conjTranspose hE
    rwa [conjTranspose_mul, conjTranspose_mul, e] at h
  rw [hR, Matrix.map_mul, Matrix.map_mul]
  calc E * (Dᵀ.map (algebraMap ℝ ℂ) * R.map (algebraMap ℝ ℂ) * D.map (algebraMap ℝ ℂ)) * Eᴴ
      = E * Dᵀ.map (algebraMap ℝ ℂ) * R.map (algebraMap ℝ ℂ) *
          (D.map (algebraMap ℝ ℂ) * Eᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = V * (E * R.map (algebraMap ℝ ℂ) * Eᴴ) * Vᴴ := by
        rw [hE, hD]
        simp only [Matrix.mul_assoc]

/-- **The saddle determinant of a constrained form**: for every regulator `S` with `A + Qᵀ S Q`
positive definite, `det [[A, Qᵀ], [-Q, 0]] = det (A + Qᵀ S Q) · det (Q (A + Qᵀ S Q)⁻¹ Qᵀ)`. -/
theorem det_fromBlocks_transpose_neg_zero {A : Matrix n n ℝ} {Q : Matrix m n ℝ}
    (S : Matrix m m ℝ) (hA : (A + Qᵀ * S * Q).PosDef) :
    (fromBlocks A Qᵀ (-Q) 0).det =
      (A + Qᵀ * S * Q).det * (Q * (A + Qᵀ * S * Q)⁻¹ * Qᵀ).det := by
  rw [← det_fromBlocks_add_mul_mul A Qᵀ Q S, det_fromBlocks_neg_zero hA.det_pos.ne'.isUnit]

/-- **The saddle determinant of a constrained positive form is positive**: for `Q` surjective and
a regulator `S` with `A + Qᵀ S Q` positive definite, `0 < det [[A, Qᵀ], [-Q, 0]]`. -/
theorem det_fromBlocks_transpose_neg_zero_pos {A : Matrix n n ℝ} {Q : Matrix m n ℝ}
    (S : Matrix m m ℝ) (hA : (A + Qᵀ * S * Q).PosDef) (hQ : IsUnit (Q * Qᵀ).det) :
    0 < (fromBlocks A Qᵀ (-Q) 0).det := by
  rw [det_fromBlocks_transpose_neg_zero S hA]
  exact mul_pos hA.det_pos (posDef_mul_inv_mul_transpose hA hQ).det_pos

/-- **The constrained Gaussian normaliser is one determinant**: for `Q` surjective and a
regulator `S` with `A + Qᵀ S Q` positive definite (`A` itself need not be definite),
`log Z(A, Q) = (n - m)/2 log 2π - ½ log det [[A, Qᵀ], [-Q, 0]]`, the determinant of the
saddle-point matrix of the constrained quadratic form on the fields and the multipliers. The
right side does not mention the regulator. -/
theorem logConstrainedGaussian_eq_sub_log_det_fromBlocks {A : Matrix n n ℝ} {Q : Matrix m n ℝ}
    (S : Matrix m m ℝ) (hA : (A + Qᵀ * S * Q).PosDef) (hQ : IsUnit (Q * Qᵀ).det) :
    logConstrainedGaussian A Q =
      ((Fintype.card n : ℝ) - Fintype.card m) / 2 * Real.log (2 * Real.pi) -
        Real.log (fromBlocks A Qᵀ (-Q) 0).det / 2 := by
  have hS := posDef_mul_inv_mul_transpose hA hQ
  rw [← logConstrainedGaussian_add hQ A S, logConstrainedGaussian_eq_of_isUnit
    hA.det_pos.ne'.isUnit hQ (isUnit_det_compression_of_posDef hA hQ),
    det_fromBlocks_transpose_neg_zero S hA, Real.log_mul hA.det_pos.ne' hS.det_pos.ne']
  ring

section Tower

universe u v

variable {Y : ℕ → Type u} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] {G : ℕ → Type v}
  [∀ j, Fintype (G j)] [∀ j, DecidableEq (G j)]

/-- **The normaliser of a Gaussian tower is one determinant**: under the hypotheses of
`Matrix.towerLogNormaliser_eq_regulated_of_posDef` (surjective steps, a symmetric fine form `A`
with `A D = 0` for the gauge directions `D` in the kernel of `Q_k`, a composed slice with
`|det (σ_tot D)| = 1` and a regulator `S` with `A + σ_totᵀ σ_tot + Q_kᵀ S Q_k` positive
definite),
`∑_{j<k} log Z^{(j)} = (n_0 - n_k)/2 log 2π - ½ log det [[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]`:
the regulated vector determinant and the block-mass determinant of the regulated one-shot form
are the determinant of the saddle-point matrix of the gauge-fixed form on the fine fields and
the multipliers of the composed constraint, which does not mention the regulator. -/
theorem towerLogNormaliser_eq_sub_log_det_fromBlocks (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    {A : Matrix (Y 0) (Y 0) ℝ} (hA : Aᵀ = A) (σ₀ : Matrix (G 0) (Y 0) ℝ)
    (σ : ∀ j, Matrix (G (j + 1)) (Y (j + 1)) ℝ) (k : ℕ) (hq : ∀ j < k, IsUnit (q j * (q j)ᵀ).det)
    {D : Matrix (Y 0) (G 0 ⊕ (Σ j : Fin k, G (j + 1))) ℝ} (hAD : A * D = 0)
    (hQD : towerConstraint q k * D = 0) (hσD : |(towerSlice q σ₀ σ k * D).det| = 1)
    (S : Matrix (Y k) (Y k) ℝ) (hPD : (A + (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k +
      (towerConstraint q k)ᵀ * S * towerConstraint q k).PosDef) :
    towerLogNormaliser q (fun j ↦ (σ j)ᵀ * σ j) (A + σ₀ᵀ * σ₀) k =
      ((Fintype.card (Y 0) : ℝ) - Fintype.card (Y k)) / 2 * Real.log (2 * Real.pi) -
        Real.log (fromBlocks (A + (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k)
          (towerConstraint q k)ᵀ (-towerConstraint q k) 0).det / 2 :=
  (towerLogNormaliser_eq_regulated_of_posDef q hA σ₀ σ k hq hAD hQD hσD S hPD).trans
    ((logConstrainedGaussian_eq_sub_log_det_add_of_posDef S hPD
      (isUnit_det_towerConstraint q k hq)).symm.trans
      (logConstrainedGaussian_eq_sub_log_det_fromBlocks S hPD
        (isUnit_det_towerConstraint q k hq)))

/-- **The increment of the normaliser between two backgrounds is one determinant ratio**: for two
towers on the same levels, each satisfying the hypotheses of
`Matrix.towerLogNormaliser_eq_sub_log_det_fromBlocks` (with regulators `S`, `S₀` that the
conclusion does not mention), the increment of `∑_j log Z^{(j)}` is
`-½ (log det [[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]] - log det [[A₀ + τ_totᵀ τ_tot, Q₀ₖᵀ],
[-Q₀ₖ, 0]])`: the constants cancel. -/
theorem towerLogNormaliser_sub_eq_log_det_fromBlocks (q q₀ : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    {A A₀ : Matrix (Y 0) (Y 0) ℝ} (hA : Aᵀ = A) (hA₀ : A₀ᵀ = A₀)
    (σ₀ τ₀ : Matrix (G 0) (Y 0) ℝ) (σ τ : ∀ j, Matrix (G (j + 1)) (Y (j + 1)) ℝ) (k : ℕ)
    (hq : ∀ j < k, IsUnit (q j * (q j)ᵀ).det) (hq₀ : ∀ j < k, IsUnit (q₀ j * (q₀ j)ᵀ).det)
    {D D₀ : Matrix (Y 0) (G 0 ⊕ (Σ j : Fin k, G (j + 1))) ℝ} (hAD : A * D = 0)
    (hA₀D₀ : A₀ * D₀ = 0) (hQD : towerConstraint q k * D = 0)
    (hQ₀D₀ : towerConstraint q₀ k * D₀ = 0) (hσD : |(towerSlice q σ₀ σ k * D).det| = 1)
    (hτD₀ : |(towerSlice q₀ τ₀ τ k * D₀).det| = 1) (S S₀ : Matrix (Y k) (Y k) ℝ)
    (hPD : (A + (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k +
      (towerConstraint q k)ᵀ * S * towerConstraint q k).PosDef)
    (hPD₀ : (A₀ + (towerSlice q₀ τ₀ τ k)ᵀ * towerSlice q₀ τ₀ τ k +
      (towerConstraint q₀ k)ᵀ * S₀ * towerConstraint q₀ k).PosDef) :
    towerLogNormaliser q (fun j ↦ (σ j)ᵀ * σ j) (A + σ₀ᵀ * σ₀) k -
        towerLogNormaliser q₀ (fun j ↦ (τ j)ᵀ * τ j) (A₀ + τ₀ᵀ * τ₀) k =
      -(Real.log (fromBlocks (A + (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k)
            (towerConstraint q k)ᵀ (-towerConstraint q k) 0).det -
          Real.log (fromBlocks (A₀ + (towerSlice q₀ τ₀ τ k)ᵀ * towerSlice q₀ τ₀ τ k)
            (towerConstraint q₀ k)ᵀ (-towerConstraint q₀ k) 0).det) / 2 := by
  rw [towerLogNormaliser_eq_sub_log_det_fromBlocks q hA σ₀ σ k hq hAD hQD hσD S hPD,
    towerLogNormaliser_eq_sub_log_det_fromBlocks q₀ hA₀ τ₀ τ k hq₀ hA₀D₀ hQ₀D₀ hτD₀ S₀ hPD₀]
  ring

end Tower

/-! ### The saddle-point matrix of an accretive form -/

section Accretive

omit [DecidableEq n] [DecidableEq m] in
/-- **The real part of the saddle form is that of its corner**: for a complex form `A` and a
constraint `Q`, `Re ⟨x, [[A, Qᴴ], [-Q, 0]] x⟩ = Re ⟨v, A v⟩`, `v` the field part of `x`: the two
constraint blocks contribute a number minus its conjugate. -/
theorem re_star_dotProduct_fromBlocks_conjTranspose_neg_zero_mulVec (A : Matrix n n ℂ)
    (Q : Matrix m n ℂ) (x : n ⊕ m → ℂ) :
    (star x ⬝ᵥ (fromBlocks A Qᴴ (-Q) 0 *ᵥ x)).re =
      (star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl))).re := by
  have hz : star (x ∘ Sum.inl) ⬝ᵥ (Qᴴ *ᵥ (x ∘ Sum.inr)) =
      star (star (x ∘ Sum.inr) ⬝ᵥ (Q *ᵥ (x ∘ Sum.inl))) := by
    rw [dotProduct_mulVec, ← star_mulVec]
    exact star_dotProduct (Q *ᵥ (x ∘ Sum.inl)) (x ∘ Sum.inr)
  have hsplit : star x ⬝ᵥ (fromBlocks A Qᴴ (-Q) 0 *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
        star (x ∘ Sum.inl) ⬝ᵥ (Qᴴ *ᵥ (x ∘ Sum.inr)) -
        star (x ∘ Sum.inr) ⬝ᵥ (Q *ᵥ (x ∘ Sum.inl)) := by
    rw [fromBlocks_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.star_apply,
      Function.comp_apply, Pi.add_apply, neg_mulVec, zero_mulVec, add_zero, Pi.neg_apply,
      mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  rw [hsplit, hz]
  simp only [RCLike.star_def, Complex.sub_re, Complex.add_re, Complex.conj_re,
    add_sub_cancel_right]

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
/-- **A Hermitian saddle-point matrix has no constraint**: if `[[A, Qᴴ], [-Q, 0]]` is Hermitian,
then `Q = 0` (its off-diagonal blocks give `Q = -Q`). So for `Q ≠ 0` the saddle-point matrix is
not Hermitian. -/
theorem eq_zero_of_isHermitian_fromBlocks_conjTranspose_neg_zero {A : Matrix n n ℂ}
    {Q : Matrix m n ℂ} (h : (fromBlocks A Qᴴ (-Q) 0).IsHermitian) : Q = 0 := by
  have h2 := (isHermitian_fromBlocks_iff.1 h).2.1
  rw [conjTranspose_conjTranspose] at h2
  ext i j
  have h4 : Q i j = -Q i j := congrFun (congrFun h2 i) j
  rw [Matrix.zero_apply]
  linear_combination h4 / 2

open scoped ComplexOrder in
/-- **The saddle-point matrix of a strictly accretive form and a surjective constraint is
invertible**: if `c ‖v‖² ≤ Re ⟨v, A v⟩` with `c > 0` and `Q Qᴴ` is invertible, then
`[[A, Qᴴ], [-Q, 0]]` is invertible: a null vector `(v, w)` has `Re ⟨v, A v⟩ = 0`, so `v = 0`, and
then `Qᴴ w = 0`, so `w = 0`. -/
theorem isUnit_det_fromBlocks_conjTranspose_neg_zero {A : Matrix n n ℂ} {Q : Matrix m n ℂ}
    {c : ℝ} (hc : 0 < c) (hA : ∀ v, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (A *ᵥ v)).re)
    (hQ : IsUnit (Q * Qᴴ).det) : IsUnit (fromBlocks A Qᴴ (-Q) 0).det := by
  refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
  obtain ⟨x, hx, hSx⟩ := exists_mulVec_eq_zero_iff.2 h0
  have hre := re_star_dotProduct_fromBlocks_conjTranspose_neg_zero_mulVec A Q x
  rw [hSx, dotProduct_zero, Complex.zero_re] at hre
  have h1 : c * (star (x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl)).re ≤ 0 :=
    (hA (x ∘ Sum.inl)).trans_eq hre.symm
  have hnn := re_star_dotProduct_self_nonneg (x ∘ Sum.inl)
  have hv0 : (star (x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl)).re = 0 :=
    le_antisymm (by nlinarith [h1, hc]) hnn
  have hv : x ∘ Sum.inl = 0 := dotProduct_star_self_eq_zero.1 (Complex.ext
    (hv0.trans Complex.zero_re.symm)
    ((Complex.nonneg_iff.1 (dotProduct_star_self_nonneg (x ∘ Sum.inl))).2.symm.trans
      Complex.zero_im.symm))
  have hrow : Qᴴ *ᵥ (x ∘ Sum.inr) = 0 := by
    funext i
    have h := congrFun hSx (Sum.inl i)
    rw [fromBlocks_mulVec, Sum.elim_inl, hv, mulVec_zero, zero_add] at h
    exact h
  have hw : x ∘ Sum.inr = 0 := by
    refine eq_zero_of_mulVec_eq_zero hQ.ne_zero ?_
    rw [← mulVec_mulVec, hrow, mulVec_zero]
  refine hx (funext fun i ↦ ?_)
  rcases i with i | i
  · exact congrFun hv i
  · exact congrFun hw i

/-- **The saddle-point matrix of an augmented strictly accretive form and a surjective
constraint is invertible**: if `c ‖v‖² ≤ Re ⟨v, (A + Qᴴ S Q) v⟩` with `c > 0` for some `S`, and
`Q Qᴴ` is invertible, then `[[A, Qᴴ], [-Q, 0]]` is invertible: its determinant is that of the
saddle-point matrix of the augmented corner `A + Qᴴ S Q` (`det_fromBlocks_add_mul_mul`), to which
`isUnit_det_fromBlocks_conjTranspose_neg_zero` applies. The corner `A` itself need not be
strictly accretive (only on the kernel of `Q`). -/
theorem isUnit_det_fromBlocks_conjTranspose_neg_zero_of_add {A : Matrix n n ℂ}
    {Q : Matrix m n ℂ} {S : Matrix m m ℂ} {c : ℝ} (hc : 0 < c)
    (hA : ∀ v, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((A + Qᴴ * S * Q) *ᵥ v)).re)
    (hQ : IsUnit (Q * Qᴴ).det) : IsUnit (fromBlocks A Qᴴ (-Q) 0).det := by
  rw [← det_fromBlocks_add_mul_mul A Qᴴ Q S]
  exact isUnit_det_fromBlocks_conjTranspose_neg_zero hc hA hQ

omit [Fintype m] [DecidableEq n] [DecidableEq m] in
/-- **A relabelled saddle-point matrix of an accretive form is accretive**: if a matrix `M` on
`F`, relabelled by `e : F ≃ n ⊕ m`, is the saddle-point matrix `[[A, Qᴴ], [-Q, 0]]` of a form `A`
with `Re ⟨v, A v⟩ ≥ 0` and any constraint `Q`, then `Re ⟨x, M x⟩ ≥ 0` for every `x`
(`re_star_dotProduct_fromBlocks_conjTranspose_neg_zero_mulVec` at `x ∘ e.symm`). -/
theorem re_star_dotProduct_mulVec_nonneg_of_reindex_eq_fromBlocks {F : Type*} [Fintype F]
    (e : F ≃ n ⊕ m) {M : Matrix F F ℂ} {A : Matrix n n ℂ} {Q : Matrix m n ℂ}
    (hM : reindex e e M = fromBlocks A Qᴴ (-Q) 0)
    (hA : ∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) (x : F → ℂ) :
    0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re := by
  have hs : Finite (n ⊕ m) := Finite.of_equiv F e
  have hm : Finite m := Finite.of_injective (Sum.inr : m → n ⊕ m) Sum.inr_injective
  let _ : Fintype m := Fintype.ofFinite m
  have h := re_star_dotProduct_fromBlocks_conjTranspose_neg_zero_mulVec A Q (x ∘ e.symm)
  have hx : star (x ∘ e.symm) ⬝ᵥ (fromBlocks A Qᴴ (-Q) 0 *ᵥ (x ∘ e.symm)) =
      star x ⬝ᵥ (M *ᵥ x) := by
    rw [← hM, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id]
    exact comp_equiv_dotProduct_comp_equiv (star x) (M *ᵥ x) e.symm
  rw [← hx, h]
  exact hA _

omit [DecidableEq n] in
/-- **A relabelled saddle-point matrix of an augmented strictly accretive form and a surjective
constraint is invertible**: if a matrix `M` on `F`, relabelled by `e : F ≃ n ⊕ m`, is
`[[A, Qᴴ], [-Q, 0]]` with `c ‖v‖² ≤ Re ⟨v, (A + Qᴴ S Q) v⟩` for some `S` and `c > 0`, and `Q Qᴴ`
is invertible, then `M` is invertible (`Matrix.det_reindex_self`,
`isUnit_det_fromBlocks_conjTranspose_neg_zero_of_add`). -/
theorem isUnit_of_reindex_eq_fromBlocks_conjTranspose_neg_zero {F : Type*} [Fintype F]
    [DecidableEq F] (e : F ≃ n ⊕ m) {M : Matrix F F ℂ} {A : Matrix n n ℂ} {Q : Matrix m n ℂ}
    {S : Matrix m m ℂ} {c : ℝ} (hc : 0 < c) (hM : reindex e e M = fromBlocks A Qᴴ (-Q) 0)
    (hA : ∀ v, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((A + Qᴴ * S * Q) *ᵥ v)).re)
    (hQ : IsUnit (Q * Qᴴ).det) : IsUnit M := by
  classical
  rw [isUnit_iff_isUnit_det, ← det_reindex_self e M, hM]
  exact isUnit_det_fromBlocks_conjTranspose_neg_zero_of_add hc hA hQ

end Accretive

/-! ### Witnesses -/

section Witness

/-- **Witness of the hypotheses of `Matrix.logConstrainedGaussian_eq_sub_log_det_fromBlocks` at
an indefinite form**: in `ℝ²` with the constraint `Q = (1 0)`, the form `A = diag (-1, 2)` is not
positive semidefinite, the regulated form `A + Qᵀ S Q` with `S = (2)` is `diag (1, 2)`, positive
definite, and `Q Qᵀ` is invertible. -/
theorem logConstrainedGaussian_fromBlocks_hypotheses_fin_two :
    ((diagonal ![-1, 2] : Matrix (Fin 2) (Fin 2) ℝ) +
        (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ * (diagonal ![2] : Matrix (Fin 1) (Fin 1) ℝ) *
          (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)).PosDef ∧
      IsUnit ((!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) *
        (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ).det ∧
      ¬ (diagonal ![-1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  have hX : (diagonal ![-1, 2] : Matrix (Fin 2) (Fin 2) ℝ) +
      (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ * (diagonal ![2] : Matrix (Fin 1) (Fin 1) ℝ) *
        (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) = diagonal ![1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]
  have hQQ : (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) * (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ =
      1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · rw [hX]
    exact posDef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num
  · rw [hQQ, det_one]
    exact isUnit_one
  · have h0 := posSemidef_diagonal_iff.1 h 0
    norm_num at h0

/-- **Witness of the hypotheses of `Matrix.isUnit_det_fromBlocks_conjTranspose_neg_zero` at a
form that is not Hermitian**: `A = diag (1 + i, 2)` on `ℂ²` has `‖v‖² ≤ Re ⟨v, A v⟩` and the sum
`Q = (1 1)` of the two coordinates has `Q Qᴴ = (2)`, invertible. -/
theorem isUnit_det_fromBlocks_conjTranspose_neg_zero_hypotheses_fin_two :
    (∀ v : Fin 2 → ℂ, 1 * (star v ⬝ᵥ v).re ≤
        (star v ⬝ᵥ ((diagonal ![1 + Complex.I, 2] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v)).re) ∧
      IsUnit ((!![1, 1] : Matrix (Fin 1) (Fin 2) ℂ) *
        (!![1, 1] : Matrix (Fin 1) (Fin 2) ℂ)ᴴ).det := by
  refine ⟨fun v ↦ ?_, ?_⟩
  · have e1 : (star v ⬝ᵥ v).re = Complex.normSq (v 0) + Complex.normSq (v 1) := by
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.add_re,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      ring
    have e2 : (star v ⬝ᵥ ((diagonal ![1 + Complex.I, 2] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v)).re =
        Complex.normSq (v 0) + 2 * Complex.normSq (v 1) := by
      simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.normSq_apply]
      ring
    rw [e1, e2]
    nlinarith [Complex.normSq_nonneg (v 1)]
  · have hQQ : (!![1, 1] : Matrix (Fin 1) (Fin 2) ℂ) * (!![1, 1] : Matrix (Fin 1) (Fin 2) ℂ)ᴴ =
        diagonal ![2] := by
      ext i j
      fin_cases i
      fin_cases j
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hQQ, det_diagonal]
    norm_num

end Witness

end Matrix

/-! ### Axiom guards -/

/-- info:
'Matrix.det_fromBlocks_add_mul_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.det_fromBlocks_add_mul_mul

/-- info:
'Matrix.det_fromBlocks_neg_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.det_fromBlocks_neg_zero

/-- info:
'Matrix.det_fromBlocks_transpose_neg_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.det_fromBlocks_transpose_neg_zero

/-- info:
'Matrix.det_fromBlocks_transpose_neg_zero_pos' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.det_fromBlocks_transpose_neg_zero_pos

/-- info:
'Matrix.logConstrainedGaussian_eq_sub_log_det_fromBlocks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.logConstrainedGaussian_eq_sub_log_det_fromBlocks

/-- info:
'Matrix.towerLogNormaliser_eq_sub_log_det_fromBlocks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.towerLogNormaliser_eq_sub_log_det_fromBlocks

/-- info:
'Matrix.towerLogNormaliser_sub_eq_log_det_fromBlocks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.towerLogNormaliser_sub_eq_log_det_fromBlocks

/-- info:
'Matrix.re_star_dotProduct_fromBlocks_conjTranspose_neg_zero_mulVec' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_star_dotProduct_fromBlocks_conjTranspose_neg_zero_mulVec

/-- info:
'Matrix.isUnit_det_fromBlocks_conjTranspose_neg_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isUnit_det_fromBlocks_conjTranspose_neg_zero

/-- info:
'Matrix.logConstrainedGaussian_fromBlocks_hypotheses_fin_two' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.logConstrainedGaussian_fromBlocks_hypotheses_fin_two

/-- info:
'Matrix.isUnit_det_fromBlocks_conjTranspose_neg_zero_hypotheses_fin_two' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isUnit_det_fromBlocks_conjTranspose_neg_zero_hypotheses_fin_two

/-- info:
'Matrix.eq_zero_of_isHermitian_fromBlocks_conjTranspose_neg_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.eq_zero_of_isHermitian_fromBlocks_conjTranspose_neg_zero

/-- info:
'Matrix.transpose_fromBlocks_mul_fromBlocks_transpose_neg_zero_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.transpose_fromBlocks_mul_fromBlocks_transpose_neg_zero_mul

/-- info:
'Matrix.mul_map_mul_conjTranspose_of_eq_transpose_mul_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_map_mul_conjTranspose_of_eq_transpose_mul_mul

/-- info:
'Matrix.isUnit_det_fromBlocks_conjTranspose_neg_zero_of_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isUnit_det_fromBlocks_conjTranspose_neg_zero_of_add

/-- info:
'Matrix.re_star_dotProduct_mulVec_nonneg_of_reindex_eq_fromBlocks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_star_dotProduct_mulVec_nonneg_of_reindex_eq_fromBlocks

/-- info:
'Matrix.isUnit_of_reindex_eq_fromBlocks_conjTranspose_neg_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isUnit_of_reindex_eq_fromBlocks_conjTranspose_neg_zero
