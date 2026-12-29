/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaugeSlice

/-!
# The normaliser of a Gaussian tower in the regulated one-shot form

The logarithm of the product of the normalisers of a renormalization group tower,
`Matrix.towerLogNormaliser q S P k = ∑_{j < k} log Z(P_j, q_j)` (T. Bałaban, CMP 109 (1987),
(1.3)–(1.4): `∑_j log Z^{(j)}`), and its increment between two backgrounds, the quantity whose
normalised constant-curvature coefficient is `B_k` of the one-loop law.

* `Matrix.logConstrainedGaussian_eq_sub_log_det_add`: **hard and soft constraints**: for `A`
  positive definite,
  `log Z(A, Q) = (n - m)/2 log 2π - ½ log det (A + Qᵀ Q) + ½ log det (1 + M(A, Q))`,
  `M(A, Q) = (Q A⁻¹ Qᵀ)⁻¹` the marginal precision: the normaliser with the δ-constraint is that
  of the operator regulated by `Qᵀ Q` (the term `Q* Q` of Bałaban's `W_B`) up to the block-mass
  determinant `det (1 + M)` (matrix determinant lemma).
  `Matrix.logConstrainedGaussian_eq_sub_log_det_add_of_posDef`: the same with any regulator `S`,
  `- ½ log det (A + Qᵀ S Q) + ½ log det (S + M(A, Q))`, for `A + Qᵀ S Q` positive definite, `A`
  itself indefinite.
* `Matrix.posDef_marginalPrecision`, `Matrix.marginalPrecision_marginalPrecision`,
  `Matrix.towerPrecision_zero_eq_marginalPrecision`: for a positive definite fine form the
  marginal precisions are `(Q P⁻¹ Qᵀ)⁻¹`, compose along constraints, and the per-scale precisions
  of a tower without level gauge fixing are `Δ^{(j)} = (Q_j P⁻¹ Q_jᵀ)⁻¹` (CMP 109 (1.5) at order
  `g⁰`, `⟨H_{1,j} B, Δ₁ H_{1,j} B⟩` with the minimal-energy response `H_{1,j}`).
* `Matrix.det_one_sub_eq_one_of_lt`: **a contour gauge has Faddeev–Popov determinant one**: a
  map `λ ↦ λ - W λ` whose off-diagonal part `W` only couples a site to sites of smaller depth
  (the parent on an axial contour, with any transport) has determinant one, for every value of
  the transports: the Faddeev–Popov determinant of an axial gauge does not depend on the
  background.
* `Matrix.towerLogNormaliser_eq_regulated`: **CMP-ID, exact form**: for a tower whose `k` steps
  are surjective, with a contour gauge (`|det (σ_tot D)| = 1`), a gauge-invariant fine form `A`
  (`A D = 0`) and any slice
  `σ_L` with the regulated form `A_L + Q_kᵀ Q_k`, `A_L = A + σ_Lᵀ σ_L`, positive definite,
  `∑_{j < k} log Z^{(j)} = (n_0 - n_k)/2 log 2π - ½ log det (A_L + Q_kᵀ Q_k)
    + ½ log det (1 + M(A_L, Q_k)) + log |det (σ_L D)|`
  (the regulator `S = 1`; the statement holds for every regulator `S` with `A_L + Q_kᵀ S Q_k`
  positive definite, with `S + M` in place of `1 + M`).
  In Bałaban's notation, with `σ_Lᵀ σ_L = D R D*` (Landau) and `H = A + D D*`, the operator is
  `A_L + Q* Q = H + W_B`, `W_B = Q* Q - D (1 - R) D*`: the normaliser of the tower is the
  regulated vector determinant, the block-mass determinant and the Faddeev–Popov determinant of the
  Landau slice. `Matrix.towerLogNormaliser_sub_eq_regulated`: the increment between two
  backgrounds is the increment of these three terms.
-/

@[expose] public section

open Matrix

namespace Matrix

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Hard and soft constraints**: for `A` positive definite and `Q` surjective,
`log Z(A, Q) = (n - m)/2 log 2π - ½ log det (A + Qᵀ Q) + ½ log det (1 + M(A, Q))`. -/
theorem logConstrainedGaussian_eq_sub_log_det_add {A : Matrix n n ℝ} (hA : A.PosDef)
    {Q : Matrix m n ℝ} (hQ : IsUnit (Q * Qᵀ).det) :
    logConstrainedGaussian A Q =
      ((Fintype.card n : ℝ) - Fintype.card m) / 2 * Real.log (2 * Real.pi) -
        Real.log (A + Qᵀ * Q).det / 2 + Real.log (1 + marginalPrecision A Q).det / 2 := by
  have hAu : IsUnit A.det := hA.det_pos.ne'.isUnit
  have hQinj : Function.Injective Qᵀ.mulVec := fun x y h ↦ by
    have h' := congrArg (Q *ᵥ ·) h
    simp only [mulVec_mulVec] at h'
    exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hQ)) h'
  have hS : (Q * A⁻¹ * Qᵀ).PosDef := by
    have := hA.inv.conjTranspose_mul_mul_same hQinj
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at this
  have hSu : IsUnit (Q * A⁻¹ * Qᵀ).det := hS.det_pos.ne'.isUnit
  have hC : IsUnit (compression (kernelProj Q) A).det := by
    refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
    have h := det_compression_kernelProj_mul_det hAu hQ
    rw [h0, zero_mul] at h
    exact (hAu.mul hSu).ne_zero h.symm
  have hM : marginalPrecision A Q = (Q * A⁻¹ * Qᵀ)⁻¹ := marginalPrecision_eq_inv hAu hQ hC
  have hMpos : (1 + marginalPrecision A Q).PosDef := by
    rw [hM]
    exact PosDef.one.add hS.inv
  -- `det (A + Qᵀ Q) = det A · det (Q A⁻¹ Qᵀ) · det (1 + M)`
  have h1 : (A + Qᵀ * Q).det = A.det * (1 + Q * A⁻¹ * Qᵀ).det := det_add_mul Qᵀ Q hAu
  have h2 : 1 + Q * A⁻¹ * Qᵀ = (Q * A⁻¹ * Qᵀ) * (1 + (Q * A⁻¹ * Qᵀ)⁻¹) := by
    rw [Matrix.mul_add, Matrix.mul_one, mul_nonsing_inv _ hSu, add_comm]
  rw [h2, det_mul, ← hM] at h1
  rw [logConstrainedGaussian_eq_of_isUnit hAu hQ hC, h1,
    Real.log_mul hAu.ne_zero (mul_ne_zero hSu.ne_zero hMpos.det_pos.ne'),
    Real.log_mul hSu.ne_zero hMpos.det_pos.ne']
  ring

/-- **A contour gauge has Faddeev–Popov determinant one**: if `W` only couples a site to sites of
smaller depth, `det (1 - W) = 1`. -/
theorem det_one_sub_eq_one_of_lt {S R : Type*} [Fintype S] [DecidableEq S] [CommRing R]
    (depth : S → ℕ) {W : Matrix S S R} (hW : ∀ x y, W x y ≠ 0 → depth y < depth x) :
    (1 - W).det = 1 := by
  have hT : (1 - W).BlockTriangular (fun x ↦ OrderDual.toDual (depth x)) := by
    intro x y hxy
    change depth x < depth y at hxy
    have hne : x ≠ y := fun h ↦ by rw [h] at hxy; exact lt_irrefl _ hxy
    rw [Matrix.sub_apply, one_apply_ne hne, zero_sub, neg_eq_zero]
    by_contra h
    exact absurd (hW x y h) (not_lt.2 hxy.le)
  rw [hT.det]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  have hblock : (1 - W).toSquareBlock (fun x ↦ OrderDual.toDual (depth x)) a = 1 := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rw [toSquareBlock_def, of_apply, Matrix.sub_apply]
    by_cases hxy : x = y
    · subst hxy
      have : W x x = 0 := by
        by_contra h
        exact lt_irrefl _ (hW x x h)
      rw [this, sub_zero, one_apply_eq, one_apply_eq]
    · have hd : depth x = depth y := OrderDual.toDual.injective (hx.trans hy.symm)
      have : W x y = 0 := by
        by_contra h
        exact absurd (hW x y h) (by omega)
      rw [one_apply_ne hxy, this, sub_zero, one_apply_ne]
      exact fun h ↦ hxy (congrArg Subtype.val h)
  rw [hblock, det_one]

/-! ### Marginal precisions of positive definite forms -/

section PosDef

variable {Q : Matrix m n ℝ}

/-- `Q P⁻¹ Qᵀ` is positive definite for `P` positive definite and `Q` surjective. -/
theorem posDef_mul_inv_mul_transpose {P : Matrix n n ℝ} (hP : P.PosDef)
    (hQ : IsUnit (Q * Qᵀ).det) : (Q * P⁻¹ * Qᵀ).PosDef := by
  have hQinj : Function.Injective Qᵀ.mulVec := fun x y h ↦ by
    have h' := congrArg (Q *ᵥ ·) h
    simp only [mulVec_mulVec] at h'
    exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hQ)) h'
  have := hP.inv.conjTranspose_mul_mul_same hQinj
  rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at this

/-- For a positive definite form the compression to the kernel of a surjective constraint is
nondegenerate. -/
theorem isUnit_det_compression_of_posDef {P : Matrix n n ℝ} (hP : P.PosDef)
    (hQ : IsUnit (Q * Qᵀ).det) : IsUnit (compression (kernelProj Q) P).det := by
  have hPu : IsUnit P.det := hP.det_pos.ne'.isUnit
  refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
  have h := det_compression_kernelProj_mul_det hPu hQ
  rw [h0, zero_mul] at h
  exact (hPu.mul (posDef_mul_inv_mul_transpose hP hQ).det_pos.ne'.isUnit).ne_zero h.symm

/-- **The marginal precision of a positive definite form** is `(Q P⁻¹ Qᵀ)⁻¹`, positive
definite. -/
theorem posDef_marginalPrecision {P : Matrix n n ℝ} (hP : P.PosDef)
    (hQ : IsUnit (Q * Qᵀ).det) :
    marginalPrecision P Q = (Q * P⁻¹ * Qᵀ)⁻¹ ∧ (marginalPrecision P Q).PosDef := by
  have hM := marginalPrecision_eq_inv hP.det_pos.ne'.isUnit hQ
    (isUnit_det_compression_of_posDef hP hQ)
  exact ⟨hM, hM ▸ (posDef_mul_inv_mul_transpose hP hQ).inv⟩

/-- **Marginal precisions compose**: `M(M(P, Q), Q') = M(P, Q' Q)` for `P` positive definite. -/
theorem marginalPrecision_marginalPrecision {p : Type*} [Fintype p] [DecidableEq p]
    {Q' : Matrix p m ℝ} {P : Matrix n n ℝ} (hP : P.PosDef) (hQ : IsUnit (Q * Qᵀ).det)
    (hQ' : IsUnit (Q' * Q'ᵀ).det) :
    marginalPrecision (marginalPrecision P Q) Q' = marginalPrecision P (Q' * Q) := by
  obtain ⟨hM, hMpos⟩ := posDef_marginalPrecision hP hQ
  have hSu := (posDef_mul_inv_mul_transpose hP hQ).det_pos.ne'.isUnit
  rw [(posDef_marginalPrecision hMpos hQ').1,
    (posDef_marginalPrecision hP (isUnit_det_mul_mul_transpose hQ hQ')).1, hM,
    nonsing_inv_nonsing_inv _ hSu, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **Hard and soft constraints for the regulated form**: for a regulator `S` with `A + Qᵀ S Q`
positive definite and `Q` surjective (`A` itself need not be definite),
`log Z(A, Q) = (n - m)/2 log 2π - ½ log det (A + Qᵀ S Q) + ½ log det (S + M(A, Q))`: the
compression of `A` to `ker Q` is that of `A + Qᵀ S Q`, and `M(A + Qᵀ S Q, Q) = M(A, Q) + S`.
CMP-ID regulates by `S = 1`; `S = w • 1` is the weighted penalty `w ‖Q x‖²`. -/
theorem logConstrainedGaussian_eq_sub_log_det_add_of_posDef {A : Matrix n n ℝ}
    {Q : Matrix m n ℝ} (S : Matrix m m ℝ) (hA : (A + Qᵀ * S * Q).PosDef)
    (hQ : IsUnit (Q * Qᵀ).det) :
    logConstrainedGaussian A Q =
      ((Fintype.card n : ℝ) - Fintype.card m) / 2 * Real.log (2 * Real.pi) -
        Real.log (A + Qᵀ * S * Q).det / 2 + Real.log (S + marginalPrecision A Q).det / 2 := by
  have hZ := logConstrainedGaussian_add hQ A S
  have hM := marginalPrecision_add hQ A S
  have hAu : IsUnit (A + Qᵀ * S * Q).det := hA.det_pos.ne'.isUnit
  have hC := isUnit_det_compression_of_posDef hA hQ
  have hMi := marginalPrecision_eq_inv hAu hQ hC
  have h1 : S + marginalPrecision A Q = (Q * (A + Qᵀ * S * Q)⁻¹ * Qᵀ)⁻¹ := by
    rw [add_comm, ← hM, hMi]
  rw [← hZ, logConstrainedGaussian_eq_of_isUnit hAu hQ hC, h1, det_nonsing_inv,
    Ring.inverse_eq_inv', Real.log_inv]
  ring

end PosDef

/-! ### The normaliser of a tower -/

section Tower

universe u v

variable {Y : ℕ → Type u} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] {G : ℕ → Type v}
  [∀ j, Fintype (G j)] [∀ j, DecidableEq (G j)]

/-- **The logarithm of the normaliser of a tower** (CMP 109 (1.3)–(1.4)):
`∑_{j < k} log Z(P_j, q_j)`, `P_j = towerPrecision q S P j`. -/
noncomputable def towerLogNormaliser (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    (S : ∀ j, Matrix (Y (j + 1)) (Y (j + 1)) ℝ) (P : Matrix (Y 0) (Y 0) ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, logConstrainedGaussian (towerPrecision q S P j) (q j)

/-- **CMP-ID, exact form.** For a tower with gauge fixing by `σ₀` on the finest fields and by
`σ_{j+1}` on the level `j + 1` whose composed slice has Faddeev–Popov determinant of absolute
value one, a symmetric fine form `A` with `A D = 0` for the gauge directions `D` in the kernel of
`Q_k`, steps nondegenerate on the kernels of the constraints, a slice `σ_L` with `σ_L D`
invertible and a regulator `S` with the regulated form `A_L + Q_kᵀ S Q_k`, `A_L = A + σ_Lᵀ σ_L`,
positive definite:
`∑_{j < k} log Z^{(j)} = (n_0 - n_k)/2 log 2π - ½ log det (A_L + Q_kᵀ S Q_k)
  + ½ log det (S + M(A_L, Q_k)) + log |det (σ_L D)|`.
The source form is `S = 1`; the left side does not depend on `S`. -/
theorem towerLogNormaliser_eq_regulated (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    {A : Matrix (Y 0) (Y 0) ℝ} (hA : Aᵀ = A) (σ₀ : Matrix (G 0) (Y 0) ℝ)
    (σ : ∀ j, Matrix (G (j + 1)) (Y (j + 1)) ℝ) (k : ℕ) (hq : ∀ j < k, IsUnit (q j * (q j)ᵀ).det)
    {D : Matrix (Y 0) (G 0 ⊕ (Σ j : Fin k, G (j + 1))) ℝ} (hAD : A * D = 0)
    (hQD : towerConstraint q k * D = 0) (hσD : |(towerSlice q σ₀ σ k * D).det| = 1)
    (hC : ∀ j < k, IsUnit (compression (kernelProj (q j))
      (towerPrecision q (fun j ↦ (σ j)ᵀ * σ j) (A + σ₀ᵀ * σ₀) j)).det)
    (σL : Matrix (G 0 ⊕ (Σ j : Fin k, G (j + 1))) (Y 0) ℝ) (hσL : IsUnit (σL * D).det)
    (S : Matrix (Y k) (Y k) ℝ)
    (hAL : (A + σLᵀ * σL + (towerConstraint q k)ᵀ * S * towerConstraint q k).PosDef) :
    towerLogNormaliser q (fun j ↦ (σ j)ᵀ * σ j) (A + σ₀ᵀ * σ₀) k =
      ((Fintype.card (Y 0) : ℝ) - Fintype.card (Y k)) / 2 * Real.log (2 * Real.pi) -
        Real.log (A + σLᵀ * σL + (towerConstraint q k)ᵀ * S * towerConstraint q k).det / 2 +
        Real.log (S + marginalPrecision (A + σLᵀ * σL) (towerConstraint q k)).det / 2 +
        Real.log |(σL * D).det| := by
  rw [towerLogNormaliser, sum_logConstrainedGaussian_eq_of_abs_det_eq_one q hA σ₀ σ k hq hAD hQD
    hσD hC σL hσL, logConstrainedGaussian_eq_sub_log_det_add_of_posDef S hAL
    (isUnit_det_towerConstraint q k hq)]

/-- **The increment of the normaliser between two backgrounds** in the regulated form: for two
towers `b`, `b₀` on the same levels, each satisfying the hypotheses of
`towerLogNormaliser_eq_regulated` with regulators `S`, `S₀`, the increment of `∑_j log Z^{(j)}`
is the increment of `-½ log det (A_L + Q_kᵀ S Q_k) + ½ log det (S + M) + log |det (σ_L D)|`: the
constants cancel. -/
theorem towerLogNormaliser_sub_eq_regulated (q q₀ : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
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
    (hτL : IsUnit (τL * D₀).det) (S S₀ : Matrix (Y k) (Y k) ℝ)
    (hAL : (A + σLᵀ * σL + (towerConstraint q k)ᵀ * S * towerConstraint q k).PosDef)
    (hA₀L : (A₀ + τLᵀ * τL + (towerConstraint q₀ k)ᵀ * S₀ * towerConstraint q₀ k).PosDef) :
    towerLogNormaliser q (fun j ↦ (σ j)ᵀ * σ j) (A + σ₀ᵀ * σ₀) k -
        towerLogNormaliser q₀ (fun j ↦ (τ j)ᵀ * τ j) (A₀ + τ₀ᵀ * τ₀) k =
      (-(Real.log (A + σLᵀ * σL + (towerConstraint q k)ᵀ * S * towerConstraint q k).det / 2) +
          Real.log (S + marginalPrecision (A + σLᵀ * σL) (towerConstraint q k)).det / 2 +
          Real.log |(σL * D).det|) -
        (-(Real.log (A₀ + τLᵀ * τL +
            (towerConstraint q₀ k)ᵀ * S₀ * towerConstraint q₀ k).det / 2) +
          Real.log (S₀ + marginalPrecision (A₀ + τLᵀ * τL) (towerConstraint q₀ k)).det / 2 +
          Real.log |(τL * D₀).det|) := by
  rw [towerLogNormaliser_eq_regulated q hA σ₀ σ k hq hAD hQD hσD hC σL hσL S hAL,
    towerLogNormaliser_eq_regulated q₀ hA₀ τ₀ τ k hq₀ hA₀D₀ hQ₀D₀ hτD₀ hC₀ τL hτL S₀ hA₀L]
  ring

/-- **The per-scale precisions of a tower without gauge fixing of the levels** are the marginal
precisions of the fine form along the composed constraints (T. Bałaban, CMP 109 (1.5) at order
`g⁰`): `P_j = M(P, Q_j) = (Q_j P⁻¹ Q_jᵀ)⁻¹` for `P` positive definite. -/
theorem towerPrecision_zero_eq_marginalPrecision (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    {P : Matrix (Y 0) (Y 0) ℝ} (hP : P.PosDef) (k : ℕ)
    (hq : ∀ j < k, IsUnit (q j * (q j)ᵀ).det) :
    towerPrecision q (fun _ ↦ 0) P k = marginalPrecision P (towerConstraint q k) := by
  induction k generalizing Y with
  | zero =>
    rw [towerPrecision_zero, towerConstraint_zero,
      (posDef_marginalPrecision hP (by simp)).1]
    simp only [Matrix.one_mul, transpose_one, Matrix.mul_one]
    exact (nonsing_inv_nonsing_inv _ hP.det_pos.ne'.isUnit).symm
  | succ k ih =>
    rw [towerPrecision_succ, add_zero, towerConstraint_succ,
      ← marginalPrecision_marginalPrecision hP (hq 0 (by omega))
        (isUnit_det_towerConstraint (Y := fun j ↦ Y (j + 1)) (fun j ↦ q (j + 1)) k
          (fun j hj ↦ hq (j + 1) (by omega)))]
    exact ih (Y := fun j ↦ Y (j + 1)) (fun j ↦ q (j + 1))
      (posDef_marginalPrecision hP (hq 0 (by omega))).2 (fun j hj ↦ hq (j + 1) (by omega))

end Tower

end Matrix
