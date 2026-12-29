/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaussianTower

/-!
# Gauge slices of constrained Gaussian normalisers

Let `A` be a symmetric form on `ℝ^n` invariant under the gauge directions `D : ℝ^g → ℝ^n`
(`A D = 0`), and `Q` a surjective constraint with the gauge directions in its kernel (`Q D = 0`).
A gauge slice `σ : ℝ^n → ℝ^g` with `σ D` invertible fixes the gauge with the form `A + σᵀ σ`.

* `Matrix.logConstrainedGaussian_add_log_abs_det_eq`: **the Faddeev–Popov identity for
  constrained normalisers**: `log Z(A + σ₁ᵀ σ₁, Q) + log |det (σ₁ D)|` does not depend on the
  slice: the determinant-line isomorphism between two gauge slices of a constrained Gaussian
  (RS7 Proposition 6.1/6.2, RS10 (3.4)). Only the nondegeneracy of one slice on `ker Q` is
  assumed; that of the other follows.
* `Matrix.towerSlice`: **the composed gauge slice of a tower**: the slice `σ₀` of the finest
  fields stacked with the slices `σ_{j+1}` of the levels pulled back by the composed constraints,
  `σ_tot = (σ₀; σ_1 Q_1; …; σ_k Q_k)`; `Matrix.transpose_towerSlice_mul_self`: its form is the
  fine gauge fixing plus the pulled-back gauge fixings of the levels.
* `Matrix.sum_logConstrainedGaussian_add_log_abs_det_eq`: **ID-DL2, exact form**. For a tower with
  gauge fixing by `σ₀` on the finest fields and `σ_{j+1}` on the level `j + 1`, a gauge-invariant
  fine form `A` and any other slice `σ_L` (for instance a Landau slice) of the gauge directions
  `D` in the kernel of the composed constraint `Q_k`,
  `∑_{j < k} log Z^{(j)} + log |det (σ_tot D)| = log Z(A + σ_Lᵀ σ_L, Q_k) + log |det (σ_L D)|`:
  the product of the normalisers of the tower is the one-shot normaliser in the gauge `σ_L` times
  the Faddeev–Popov determinant `|det (σ_L D)|`, divided by the Faddeev–Popov determinant of the
  composed slice. For a composed slice with `|det (σ_tot D)| = 1` (a contour gauge,
  `Matrix.sum_logConstrainedGaussian_eq_of_abs_det_eq_one`) this is RS10 (3.4) with `K_k = 1`:
  the quotient of the two sides is identically `1`, so every jet of its logarithm in the
  background vanishes.
* `Matrix.posDef_add_transpose_mul_self_add_iff`: **the slice only fixes the gauge**:
  `A + σᵀ σ + Qᵀ Q` is positive definite iff `A + Qᵀ Q` is positive off the range of `D`;
  for the composed slice of a tower, `Matrix.posDef_towerSlice_iff`.
-/

@[expose] public section

open Matrix

namespace Matrix

variable {n m g : Type*} [Fintype n] [Fintype m] [Fintype g] [DecidableEq n] [DecidableEq m]
  [DecidableEq g]

/-- **The Faddeev–Popov identity for constrained Gaussian normalisers.** Let `A` be symmetric
with `A D = 0`, `Q` surjective with `Q D = 0`, and `σ₁`, `σ₂` gauge slices with `σᵢ D`
invertible, the first nondegenerate on `ker Q`. Then
`log Z(A + σ₁ᵀ σ₁, Q) + log |det (σ₁ D)| = log Z(A + σ₂ᵀ σ₂, Q) + log |det (σ₂ D)|`. -/
theorem logConstrainedGaussian_add_log_abs_det_eq {Q : Matrix m n ℝ} (hQ : IsUnit (Q * Qᵀ).det)
    {A : Matrix n n ℝ} (hA : Aᵀ = A) {D : Matrix n g ℝ} (hAD : A * D = 0) (hQD : Q * D = 0)
    {σ₁ σ₂ : Matrix g n ℝ} (hσ₁ : IsUnit (σ₁ * D).det) (hσ₂ : IsUnit (σ₂ * D).det)
    (hC₁ : IsUnit (compression (kernelProj Q) (A + σ₁ᵀ * σ₁)).det) :
    logConstrainedGaussian (A + σ₁ᵀ * σ₁) Q + Real.log |(σ₁ * D).det| =
        logConstrainedGaussian (A + σ₂ᵀ * σ₂) Q + Real.log |(σ₂ * D).det| ∧
      IsUnit (compression (kernelProj Q) (A + σ₂ᵀ * σ₂)).det := by
  obtain ⟨F, hQF, hF, ⟨e⟩⟩ := exists_kernelBasis hQ
  set D' := (Fᵀ * F)⁻¹ * Fᵀ * D
  have hFD' : F * D' = D := by
    have h := kernelProj_mul_of_mul_eq_zero hQD
    rw [kernelProj_eq e hQF hF hQ] at h
    rw [← h]
    simp only [D', Matrix.mul_assoc]
  set A' := Fᵀ * A * F
  have hA' : A'ᵀ = A' := by
    simp only [A', transpose_mul, transpose_transpose, hA, Matrix.mul_assoc]
  have hA'D' : A' * D' = 0 := by
    rw [show A' * D' = Fᵀ * A * (F * D') by simp only [A', Matrix.mul_assoc], hFD',
      Matrix.mul_assoc, hAD, Matrix.mul_zero]
  have hσD (σ : Matrix g n ℝ) : σ * F * D' = σ * D := by rw [Matrix.mul_assoc, hFD']
  have hform (σ : Matrix g n ℝ) : Fᵀ * (A + σᵀ * σ) * F = A' + (σ * F)ᵀ * (σ * F) := by
    rw [Matrix.mul_add, Matrix.add_mul, transpose_mul]
    simp only [A', Matrix.mul_assoc]
  -- `D'` is injective, so its transpose has a kernel basis
  have hD'D' : IsUnit (D'ᵀ * D'ᵀᵀ).det := by
    rw [transpose_transpose]
    refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
    obtain ⟨v, hv, hDv⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h1 : D' *ᵥ v = 0 := by
      have h2 := congrArg (v ⬝ᵥ ·) hDv
      simp only [dotProduct_zero] at h2
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h2
      exact dotProduct_self_eq_zero.1 h2
    apply hv
    have h3 : (σ₁ * D) *ᵥ v = 0 := by
      rw [← hσD, ← mulVec_mulVec, h1, mulVec_zero]
    exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hσ₁))
      (h3.trans (mulVec_zero _).symm)
  obtain ⟨F', hDF', hF', ⟨e'⟩⟩ := exists_kernelBasis hD'D'
  have hD'' : IsUnit (D'ᵀ * D').det := by rwa [transpose_transpose] at hD'D'
  have key (σ : Matrix g n ℝ) (hσ : IsUnit (σ * D).det) :
      (compression (kernelProj Q) (A + σᵀ * σ)).det * (Fᵀ * F).det * (D'ᵀ * D').det *
        (F'ᵀ * F').det = (σ * D).det ^ 2 * (F'ᵀ * A' * F').det := by
    rw [det_compression_kernelProj_mul e hQF hQ, hform, ← hσD]
    exact det_add_transpose_mul_self_mul_det_eq e' hDF' hA' hA'D' (by rwa [hσD])
  have k₁ := key σ₁ hσ₁
  have k₂ := key σ₂ hσ₂
  set c₁ := (compression (kernelProj Q) (A + σ₁ᵀ * σ₁)).det
  set c₂ := (compression (kernelProj Q) (A + σ₂ᵀ * σ₂)).det
  have hf : (Fᵀ * F).det ≠ 0 := hF.ne_zero
  have hd : (D'ᵀ * D').det ≠ 0 := hD''.ne_zero
  have hf' : (F'ᵀ * F').det ≠ 0 := hF'.ne_zero
  -- `c₁ (det σ₂ D)² = c₂ (det σ₁ D)²`
  have hc : c₁ * (σ₂ * D).det ^ 2 = c₂ * (σ₁ * D).det ^ 2 := by
    have : (Fᵀ * F).det * (D'ᵀ * D').det * (F'ᵀ * F').det * (c₁ * (σ₂ * D).det ^ 2) =
        (Fᵀ * F).det * (D'ᵀ * D').det * (F'ᵀ * F').det * (c₂ * (σ₁ * D).det ^ 2) := by
      linear_combination (σ₂ * D).det ^ 2 * k₁ - (σ₁ * D).det ^ 2 * k₂
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hf hd) hf') this
  have hc₂ : c₂ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hc
    exact (hC₁.mul (hσ₂.pow 2)).ne_zero hc
  refine ⟨?_, isUnit_iff_ne_zero.2 hc₂⟩
  have hlog := congrArg Real.log hc
  rw [Real.log_mul hC₁.ne_zero (pow_ne_zero 2 hσ₂.ne_zero),
    Real.log_mul hc₂ (pow_ne_zero 2 hσ₁.ne_zero), Real.log_pow, Real.log_pow] at hlog
  simp only [logConstrainedGaussian, Real.log_abs]
  linear_combination (-1 / 2 : ℝ) * hlog

omit [DecidableEq n] [DecidableEq m] in
/-- **A sliced form is positive definite iff it is positive off the gauge directions**: for a
symmetric `A` and a constraint `Q` annihilating the gauge directions `D`, and a slice `σ` with
`σ D` invertible, `(A + σᵀ σ + Qᵀ Q).PosDef ↔ ∀ x ∉ range D, 0 < x ⬝ (A + Qᵀ Q) x`. -/
theorem posDef_add_transpose_mul_self_add_iff {A : Matrix n n ℝ} (hA : Aᵀ = A)
    {Q : Matrix m n ℝ} {σ : Matrix g n ℝ} {D : Matrix n g ℝ} (hAD : A * D = 0)
    (hQD : Q * D = 0) (hσD : IsUnit (σ * D).det) :
    (A + σᵀ * σ + Qᵀ * Q).PosDef ↔
      ∀ x : n → ℝ, (∀ ω, D *ᵥ ω ≠ x) → 0 < x ⬝ᵥ ((A + Qᵀ * Q) *ᵥ x) := by
  have hFt : (A + Qᵀ * Q)ᵀ = A + Qᵀ * Q := by
    rw [transpose_add, hA, transpose_mul, transpose_transpose]
  have hFD : (A + Qᵀ * Q) * D = 0 := by
    rw [Matrix.add_mul, hAD, Matrix.mul_assoc, hQD, Matrix.mul_zero, add_zero]
  have hinv : ∀ x ω, (x + D *ᵥ ω) ⬝ᵥ ((A + Qᵀ * Q) *ᵥ (x + D *ᵥ ω)) =
      x ⬝ᵥ ((A + Qᵀ * Q) *ᵥ x) := by
    intro x ω
    have h0 : (A + Qᵀ * Q) *ᵥ (D *ᵥ ω) = 0 := by rw [mulVec_mulVec, hFD, zero_mulVec]
    have h1 : (D *ᵥ ω) ⬝ᵥ ((A + Qᵀ * Q) *ᵥ x) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hFt, h0, zero_dotProduct]
    rw [mulVec_add, h0, add_zero, add_dotProduct, h1, add_zero]
  have hσ : ∀ x, x ⬝ᵥ ((σᵀ * σ) *ᵥ x) = (σ *ᵥ x) ⬝ᵥ (σ *ᵥ x) := fun x ↦ by
    rw [← mulVec_mulVec, dotProduct_mulVec x σᵀ (σ *ᵥ x), vecMul_transpose]
  have hM : ∀ x, x ⬝ᵥ ((A + σᵀ * σ + Qᵀ * Q) *ᵥ x) =
      x ⬝ᵥ ((A + Qᵀ * Q) *ᵥ x) + (σ *ᵥ x) ⬝ᵥ (σ *ᵥ x) := fun x ↦ by
    rw [add_right_comm, add_mulVec (A + Qᵀ * Q) (σᵀ * σ) x, dotProduct_add, hσ]
  have hnn : ∀ v : g → ℝ, 0 ≤ v ⬝ᵥ v := fun v ↦ Fintype.sum_nonneg fun i ↦ mul_self_nonneg (v i)
  have hinj : Function.Injective (σ * D).mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hσD)
  constructor
  · intro hP x hx
    have hy : σ *ᵥ (x - D *ᵥ ((σ * D)⁻¹ *ᵥ (σ *ᵥ x))) = 0 := by
      rw [mulVec_sub, mulVec_mulVec ((σ * D)⁻¹ *ᵥ (σ *ᵥ x)) σ D,
        mulVec_mulVec (σ *ᵥ x) (σ * D) (σ * D)⁻¹, mul_nonsing_inv _ hσD, one_mulVec, sub_self]
    have hy0 : x - D *ᵥ ((σ * D)⁻¹ *ᵥ (σ *ᵥ x)) ≠ 0 := fun h ↦
      hx ((σ * D)⁻¹ *ᵥ (σ *ᵥ x)) (sub_eq_zero.1 h).symm
    have h := hP.dotProduct_mulVec_pos hy0
    rw [star_trivial, hM, hy, dotProduct_zero, add_zero,
      ← hinv _ ((σ * D)⁻¹ *ᵥ (σ *ᵥ x)), sub_add_cancel] at h
    exact h
  · intro hpos
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add,
        transpose_mul, transpose_transpose, hA]
    · rw [star_trivial, hM]
      by_cases hr : ∃ ω, D *ᵥ ω = x
      · obtain ⟨ω, rfl⟩ := hr
        have h0 := hinv 0 ω
        rw [zero_add, mulVec_zero, dotProduct_zero] at h0
        have hω : ω ≠ 0 := fun h ↦ hx (by rw [h, mulVec_zero])
        have hs : σ *ᵥ (D *ᵥ ω) ≠ 0 := by
          rw [mulVec_mulVec]
          intro h
          exact hω (hinj (by rw [h, mulVec_zero]))
        rw [h0, zero_add]
        exact lt_of_le_of_ne (hnn _) fun h ↦ hs (dotProduct_self_eq_zero.1 h.symm)
      · exact add_pos_of_pos_of_nonneg (hpos x fun ω h ↦ hr ⟨ω, h⟩) (hnn _)

/-- The Gram form of a matrix with rows in blocks is the sum of the Gram forms of the blocks. -/
theorem transpose_of_sigma_mul_self {X : Type*} {ι : Type*} [Fintype ι]
    {R : ι → Type*} [∀ i, Fintype (R i)] (B : ∀ i, Matrix (R i) X ℝ) :
    (Matrix.of fun (r : Σ i, R i) x ↦ B r.1 r.2 x)ᵀ * Matrix.of (fun (r : Σ i, R i) x ↦
      B r.1 r.2 x) = ∑ i, (B i)ᵀ * B i := by
  ext x y
  simp only [Matrix.mul_apply, transpose_apply, of_apply, Fintype.sum_sigma, Matrix.sum_apply]

/-! ### The composed gauge slice of a tower -/

section Tower

universe u v

variable {Y : ℕ → Type u} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] {G : ℕ → Type v}
  [∀ j, Fintype (G j)] [∀ j, DecidableEq (G j)]

/-- **The composed gauge slice of a tower**: the slice `σ₀` of the finest fields stacked with the
slices `σ_{j+1}` of the levels `j + 1 ≤ k` pulled back by the composed constraints,
`(σ₀; σ_1 Q_1; …; σ_k Q_k)`. -/
noncomputable def towerSlice (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ) (σ₀ : Matrix (G 0) (Y 0) ℝ)
    (σ : ∀ j, Matrix (G (j + 1)) (Y (j + 1)) ℝ) (k : ℕ) :
    Matrix (G 0 ⊕ (Σ j : Fin k, G (j + 1))) (Y 0) ℝ :=
  fromRows σ₀ (Matrix.of fun r x ↦ (σ r.1 * towerConstraint q (r.1 + 1)) r.2 x)

omit [∀ j, DecidableEq (G j)] in
/-- The form of the composed slice is the fine gauge fixing plus the pulled-back gauge fixings
of the levels. -/
theorem transpose_towerSlice_mul_self (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    (σ₀ : Matrix (G 0) (Y 0) ℝ) (σ : ∀ j, Matrix (G (j + 1)) (Y (j + 1)) ℝ) (k : ℕ) :
    (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k =
      σ₀ᵀ * σ₀ + towerPullback q (fun j ↦ (σ j)ᵀ * σ j) k := by
  rw [towerSlice, transpose_fromRows, fromCols_mul_fromRows, towerPullback_eq_sum]
  congr 1
  rw [transpose_of_sigma_mul_self (R := fun j : Fin k ↦ G (j + 1))
    (fun j ↦ σ j * towerConstraint q (j + 1)),
    Fin.sum_univ_eq_sum_range (fun j ↦ (σ j * towerConstraint q (j + 1))ᵀ *
      (σ j * towerConstraint q (j + 1))) k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **ID-DL2, exact form.** For a tower with gauge fixing by `σ₀` on the finest fields and by
`σ_{j+1}` on the level `j + 1`, a symmetric fine form `A` invariant under the gauge directions
`D` (`A D = 0`), which lie in the kernel of the composed constraint `Q_k` and are parametrized by
the rows of the composed slice (`σ_tot D` square and invertible), steps nondegenerate on the
kernels of the constraints, and any other slice `σ_L` with `σ_L D` invertible:
`∑_{j < k} log Z^{(j)} + log |det (σ_tot D)| = log Z(A + σ_Lᵀ σ_L, Q_k) + log |det (σ_L D)|`. -/
theorem sum_logConstrainedGaussian_add_log_abs_det_eq (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    {A : Matrix (Y 0) (Y 0) ℝ} (hA : Aᵀ = A) (σ₀ : Matrix (G 0) (Y 0) ℝ)
    (σ : ∀ j, Matrix (G (j + 1)) (Y (j + 1)) ℝ) (k : ℕ) (hq : ∀ j < k, IsUnit (q j * (q j)ᵀ).det)
    {D : Matrix (Y 0) (G 0 ⊕ (Σ j : Fin k, G (j + 1))) ℝ} (hAD : A * D = 0)
    (hQD : towerConstraint q k * D = 0) (hσD : IsUnit (towerSlice q σ₀ σ k * D).det)
    (hC : ∀ j < k, IsUnit (compression (kernelProj (q j))
      (towerPrecision q (fun j ↦ (σ j)ᵀ * σ j) (A + σ₀ᵀ * σ₀) j)).det)
    (σL : Matrix (G 0 ⊕ (Σ j : Fin k, G (j + 1))) (Y 0) ℝ) (hσL : IsUnit (σL * D).det) :
    ∑ j ∈ Finset.range k, logConstrainedGaussian
        (towerPrecision q (fun j ↦ (σ j)ᵀ * σ j) (A + σ₀ᵀ * σ₀) j) (q j) +
          Real.log |(towerSlice q σ₀ σ k * D).det| =
      logConstrainedGaussian (A + σLᵀ * σL) (towerConstraint q k) + Real.log |(σL * D).det| := by
  obtain ⟨hsum, hone⟩ := sum_logConstrainedGaussian_towerPrecision q _ _ k hq hC
  have hform : A + σ₀ᵀ * σ₀ + towerPullback q (fun j ↦ (σ j)ᵀ * σ j) k =
      A + (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k := by
    rw [transpose_towerSlice_mul_self, add_assoc]
  rw [hform] at hsum hone
  rw [hsum]
  exact (logConstrainedGaussian_add_log_abs_det_eq (isUnit_det_towerConstraint q k hq) hA hAD
    hQD hσD hσL hone).1

/-- **RS10 (3.4) for a contour gauge**: if the composed slice has Faddeev–Popov determinant of
absolute value one, the product of the normalisers of the tower is the one-shot normaliser in
any other gauge `σ_L` times its Faddeev–Popov determinant:
`∑_{j < k} log Z^{(j)} = log Z(A + σ_Lᵀ σ_L, Q_k) + log |det (σ_L D)|`. -/
theorem sum_logConstrainedGaussian_eq_of_abs_det_eq_one (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    {A : Matrix (Y 0) (Y 0) ℝ} (hA : Aᵀ = A) (σ₀ : Matrix (G 0) (Y 0) ℝ)
    (σ : ∀ j, Matrix (G (j + 1)) (Y (j + 1)) ℝ) (k : ℕ) (hq : ∀ j < k, IsUnit (q j * (q j)ᵀ).det)
    {D : Matrix (Y 0) (G 0 ⊕ (Σ j : Fin k, G (j + 1))) ℝ} (hAD : A * D = 0)
    (hQD : towerConstraint q k * D = 0) (hσD : |(towerSlice q σ₀ σ k * D).det| = 1)
    (hC : ∀ j < k, IsUnit (compression (kernelProj (q j))
      (towerPrecision q (fun j ↦ (σ j)ᵀ * σ j) (A + σ₀ᵀ * σ₀) j)).det)
    (σL : Matrix (G 0 ⊕ (Σ j : Fin k, G (j + 1))) (Y 0) ℝ) (hσL : IsUnit (σL * D).det) :
    ∑ j ∈ Finset.range k, logConstrainedGaussian
        (towerPrecision q (fun j ↦ (σ j)ᵀ * σ j) (A + σ₀ᵀ * σ₀) j) (q j) =
      logConstrainedGaussian (A + σLᵀ * σL) (towerConstraint q k) + Real.log |(σL * D).det| := by
  have hσD' : IsUnit (towerSlice q σ₀ σ k * D).det :=
    isUnit_iff_ne_zero.2 fun h0 ↦ by rw [h0, abs_zero] at hσD; exact zero_ne_one hσD
  have h := sum_logConstrainedGaussian_add_log_abs_det_eq q hA σ₀ σ k hq hAD hQD hσD' hC σL hσL
  rwa [hσD, Real.log_one, add_zero] at h

/-- **The regulated form of a tower is positive definite iff it is positive off the gauge
directions** (`hPD` of `Matrix.towerLogNormaliser_eq_regulated_of_posDef` without the slice): for a
composed slice with `|det (σ_tot D)| = 1`,
`(A + σ_totᵀ σ_tot + Q_kᵀ Q_k).PosDef ↔ ∀ x ∉ range D, 0 < x ⬝ (A + Q_kᵀ Q_k) x`. -/
theorem posDef_towerSlice_iff (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ) {A : Matrix (Y 0) (Y 0) ℝ}
    (hA : Aᵀ = A) (σ₀ : Matrix (G 0) (Y 0) ℝ) (σ : ∀ j, Matrix (G (j + 1)) (Y (j + 1)) ℝ)
    (k : ℕ) {D : Matrix (Y 0) (G 0 ⊕ (Σ j : Fin k, G (j + 1))) ℝ} (hAD : A * D = 0)
    (hQD : towerConstraint q k * D = 0) (hσD : |(towerSlice q σ₀ σ k * D).det| = 1) :
    (A + (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k +
        (towerConstraint q k)ᵀ * towerConstraint q k).PosDef ↔
      ∀ x : Y 0 → ℝ, (∀ ω, D *ᵥ ω ≠ x) →
        0 < x ⬝ᵥ ((A + (towerConstraint q k)ᵀ * towerConstraint q k) *ᵥ x) :=
  posDef_add_transpose_mul_self_add_iff hA hAD hQD
    (isUnit_iff_ne_zero.2 fun h0 ↦ by rw [h0, abs_zero] at hσD; exact zero_ne_one hσD)

end Tower

end Matrix
