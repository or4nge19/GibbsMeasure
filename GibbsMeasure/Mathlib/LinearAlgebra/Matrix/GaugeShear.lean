/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.MarginalPrecision

/-!
# Determinant-one shears between gauge-covariant constraints

The constrained Gaussian normaliser `log Z(P, Q) = logConstrainedGaussian P Q` of
`∫ δ(Q x) e^{-⟨x, P x⟩/2} dx` (coarea normalisation of `δ`) under a linear change of variables, and
the exact transfer between two constraints `Q_R`, `Q_B = Q_R - X_c Λ` that intertwine the gauge
directions differently (a change of the averaging constraint of a block-spin step inside its
Gaussian integral):

* `Matrix.logConstrainedGaussian_transpose_mul_mul_of_isUnit`,
  `Matrix.logConstrainedGaussian_transpose_mul_mul`: **change of variables**:
  `log Z(Vᵀ P V, Q V) = log Z(P, Q) - log |det V|` for invertible `V`;
* `Matrix.mul_add_mul_one_sub_mul_eq_one`: a simultaneous right inverse `E₁ = E₀ + Z (1 - T E₀)` of
  `ρ` and `T`; `Matrix.exists_mul_eq_one_and_mul_eq_one_of_forall_exists`: such an `E₁` exists
  once `T` is onto from `ker ρ` and `ρ ρᵀ = 1`;
* `Matrix.det_one_sub_mul_mul_eq_one_and`: **the shears** `V = 1 - X E Λ`, `Φ = 1 - E (ρ - T)` have
  determinant `1`, `Q_R V = Q_B`, `V X = X Φ`, `ρ Φ = T`, from
  `Q_R X = X_c ρ`, `Λ X = ρ - T`, `ρ E = T E = 1`;
* `Matrix.logConstrainedGaussian_shear`: **the normaliser is unchanged**:
  `log Z(A + S_Bᵀ S_B, Q_B) = log Z(A + S_Rᵀ S_R, Q_R)`, `S_B = S_R V`, for a symmetric `A` with
  `A X = 0`: a replacement of the constraint licensed by the determinant identity, not by the
  equality of gauge kernels.

* `Matrix.transpose_mul_self_eq_one_and_of_sum_equiv`: the coordinate isometries `C_R`, `ρ` of a
  partition `g ⊕ c ≃ l` of the sites are orthogonal blocks;
  `Matrix.exists_kernelBasis_of_shear`: the basis `C_B = Φ⁻¹ C_R` of `ker T`;
* `Matrix.det_mul_comm_of_equiv`: `det (M N) = det (N M)` for `M : Matrix n p`, `N : Matrix p n`
  and `p ≃ n`;
* `Matrix.det_transpose_mul_self_eq_of_mul_eq`: **the coarea factor of the shear**:
  for `[C_R | ρᵀ]` orthogonal, `det Φ = 1` and `ρ Φ = T`, the basis `C_B = Φ⁻¹ C_R` of `ker T` has
  `det (C_Bᵀ C_B) = det (T Tᵀ)` (from the general Gram identity
  `Matrix.det_transpose_mul_self_mul_det_eq_of_mul_eq`).

* `Matrix.log_det_transpose_mul_mul_self_mul_eq`: **the Landau ghost factor** (in
  determinant form): with that coarea factor, `K_s = T P_s⁻² Tᵀ` is positive definite and
  `½ log det (C_Bᵀ Δ² C_B) = log det P_s + ½ log det K_s`, `P_s = Δ + a Tᵀ T` (from the general
  `Matrix.det_transpose_mul_mul_self_mul_mul_det_eq`, valid for every `a`).

* `Matrix.eq_zero_of_mulVec_eq_zero_of_shear`: `X` is injective on `ker T` (so `P_s` is positive
  definite); `Matrix.det_mul_mul_sq_eq_of_transpose_mul_self_eq`: a Landau slice `σ`
  (`σᵀ σ = X R Xᵀ`, `R` the projection onto `Δ C`) has `det (σ X C)² = det (Cᵀ Δ² C)`;
  `Matrix.logConstrainedGaussian_shear_of_target`:
  the shear with its hypotheses at `Q_B`; `Matrix.posDef_add_transpose_mul_self_add_of_shear`: the
  positivity of a sliced form passes from `Q_B` to `Q_R`. The realised identity
  assembling these is `Matrix.logConstrainedGaussian_add_log_abs_det_eq_landau`
  (`GaugeShearLandau`).
-/

@[expose] public section

open Matrix Real

namespace Matrix

section ChangeOfVariables

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Change of variables in a constrained Gaussian normaliser, invertible form**: for invertible
`P` and `V`, `log Z(Vᵀ P V, Q V) = log Z(P, Q) - log |det V|`
(`logConstrainedGaussian_eq_of_isUnit`: `det (Vᵀ P V) = det V² det P` and
`(Q V) (Vᵀ P V)⁻¹ (Q V)ᵀ = Q P⁻¹ Qᵀ`). -/
theorem logConstrainedGaussian_transpose_mul_mul_of_isUnit {P V : Matrix n n ℝ} {Q : Matrix m n ℝ}
    (hP : IsUnit P.det) (hV : IsUnit V.det) (hQ : IsUnit (Q * Qᵀ).det)
    (hC : IsUnit (compression (kernelProj Q) P).det) :
    logConstrainedGaussian (Vᵀ * P * V) (Q * V) =
      logConstrainedGaussian P Q - Real.log |V.det| := by
  have hVt : IsUnit Vᵀ.det := by rwa [det_transpose]
  have hP' : IsUnit (Vᵀ * P * V).det := by
    rw [det_mul, det_mul]
    exact (hVt.mul hP).mul hV
  have hVV : IsUnit (V * Vᵀ).det := by
    rw [det_mul]
    exact hV.mul hVt
  have hinj : Function.Injective Qᵀ.mulVec := fun x y h ↦ by
    have h' := congrArg (Q *ᵥ ·) h
    simp only [mulVec_mulVec] at h'
    exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hQ)) h'
  have hPD := (posDef_mul_transpose hVV).conjTranspose_mul_mul_same hinj
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at hPD
  have hQ' : IsUnit ((Q * V) * (Q * V)ᵀ).det := by
    rw [transpose_mul, show Q * V * (Vᵀ * Qᵀ) = Q * (V * Vᵀ) * Qᵀ by
      simp only [Matrix.mul_assoc]]
    exact hPD.det_pos.ne'.isUnit
  have hinv : Q * V * (Vᵀ * P * V)⁻¹ * (Q * V)ᵀ = Q * P⁻¹ * Qᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_mul]
    calc Q * V * (V⁻¹ * (P⁻¹ * Vᵀ⁻¹)) * (Vᵀ * Qᵀ) =
          Q * (V * V⁻¹) * P⁻¹ * (Vᵀ⁻¹ * Vᵀ) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * P⁻¹ * Qᵀ := by
          rw [Matrix.mul_nonsing_inv V hV, Matrix.nonsing_inv_mul Vᵀ hVt, Matrix.mul_one,
            Matrix.mul_one]
  have h0 := det_compression_kernelProj_mul_det hP hQ
  have hS : (Q * P⁻¹ * Qᵀ).det ≠ 0 := fun h0' ↦ by
    rw [h0', mul_zero] at h0
    exact (hC.mul hQ).ne_zero h0
  have hC' : IsUnit (compression (kernelProj (Q * V)) (Vᵀ * P * V)).det := by
    have h1 := det_compression_kernelProj_mul_det hP' hQ'
    rw [hinv] at h1
    refine isUnit_iff_ne_zero.2 fun hz ↦ ?_
    rw [hz, zero_mul] at h1
    exact mul_ne_zero hP'.ne_zero hS h1.symm
  rw [logConstrainedGaussian_eq_of_isUnit hP' hQ' hC', logConstrainedGaussian_eq_of_isUnit hP hQ hC,
    hinv, det_mul, det_mul, det_transpose,
    Real.log_mul (mul_ne_zero hV.ne_zero hP.ne_zero) hV.ne_zero,
    Real.log_mul hV.ne_zero hP.ne_zero, Real.log_abs]
  ring

/-- **Change of variables in a constrained Gaussian normaliser**: for invertible `V`, a surjective
constraint `Q`, a form `P` whose compression to `ker Q` and whose `P + Qᵀ Q` are invertible,
`log Z(Vᵀ P V, Q V) = log Z(P, Q) - log |det V|`: the substitution `x = V x'` in
`∫ δ(Q x) e^{-⟨x, P x⟩/2} dx` with the coarea normalisation of `δ` (`logConstrainedGaussian_add`
reduces to the invertible form `P + Qᵀ Q`). -/
theorem logConstrainedGaussian_transpose_mul_mul {P V : Matrix n n ℝ} {Q : Matrix m n ℝ}
    (hV : IsUnit V.det) (hQ : IsUnit (Q * Qᵀ).det) (hPQ : IsUnit (P + Qᵀ * Q).det)
    (hC : IsUnit (compression (kernelProj Q) P).det) :
    logConstrainedGaussian (Vᵀ * P * V) (Q * V) =
      logConstrainedGaussian P Q - Real.log |V.det| := by
  have hVt : IsUnit Vᵀ.det := by rwa [det_transpose]
  have hVV : IsUnit (V * Vᵀ).det := by
    rw [det_mul]
    exact hV.mul hVt
  have hinj : Function.Injective Qᵀ.mulVec := fun x y h ↦ by
    have h' := congrArg (Q *ᵥ ·) h
    simp only [mulVec_mulVec] at h'
    exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hQ)) h'
  have hPD := (posDef_mul_transpose hVV).conjTranspose_mul_mul_same hinj
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at hPD
  have hQ' : IsUnit ((Q * V) * (Q * V)ᵀ).det := by
    rw [transpose_mul, show Q * V * (Vᵀ * Qᵀ) = Q * (V * Vᵀ) * Qᵀ by
      simp only [Matrix.mul_assoc]]
    exact hPD.det_pos.ne'.isUnit
  have hPQ1 : IsUnit (P + Qᵀ * (1 : Matrix m m ℝ) * Q).det := by rwa [Matrix.mul_one]
  have hC1 : IsUnit (compression (kernelProj Q) (P + Qᵀ * (1 : Matrix m m ℝ) * Q)).det := by
    rwa [compression_kernelProj_add hQ]
  have e : Vᵀ * P * V + (Q * V)ᵀ * (1 : Matrix m m ℝ) * (Q * V) =
      Vᵀ * (P + Qᵀ * (1 : Matrix m m ℝ) * Q) * V := by
    rw [transpose_mul, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [← logConstrainedGaussian_add hQ' (Vᵀ * P * V) (1 : Matrix m m ℝ), e,
    logConstrainedGaussian_transpose_mul_mul_of_isUnit hPQ1 hV hQ hC1,
    logConstrainedGaussian_add hQ]

end ChangeOfVariables

section Shear

variable {R : Type*} [CommRing R] {e l f c : Type*} [Fintype e] [Fintype l] [Fintype f] [Fintype c]
  [DecidableEq e] [DecidableEq l] [DecidableEq f] [DecidableEq c]

omit [DecidableEq l] in
/-- **A simultaneous right inverse of two constraints**: if `ρ E₀ = 1` and `Z` is a
right inverse of `T` with range in `ker ρ` (`T Z = 1`, `ρ Z = 0`), then
`E₁ = E₀ + Z (1 - T E₀)` is a right inverse of both: `ρ E₁ = T E₁ = 1`. -/
theorem mul_add_mul_one_sub_mul_eq_one {ρ T : Matrix c l R} {E₀ Z : Matrix l c R}
    (hρE : ρ * E₀ = 1) (hTZ : T * Z = 1) (hρZ : ρ * Z = 0) :
    ρ * (E₀ + Z * (1 - T * E₀)) = 1 ∧ T * (E₀ + Z * (1 - T * E₀)) = 1 := by
  constructor
  · rw [Matrix.mul_add, hρE, ← Matrix.mul_assoc, hρZ, Matrix.zero_mul, add_zero]
  · rw [Matrix.mul_add, ← Matrix.mul_assoc, hTZ, Matrix.one_mul, add_sub_cancel]

omit [DecidableEq l] [Fintype c] in
/-- **A simultaneous right inverse from the onto property on `ker ρ`**: if `ρ ρᵀ = 1` and every
`y` is `T x` for some `x` with `ρ x = 0`, then some `E` has `ρ E = T E = 1`:
`E = ρᵀ + Z (1 - T ρᵀ)` (`Matrix.mul_add_mul_one_sub_mul_eq_one`) with the columns of `Z` chosen
in `ker ρ`. -/
theorem exists_mul_eq_one_and_mul_eq_one_of_forall_exists [Finite c] {ρ T : Matrix c l R}
    (hρ : ρ * ρᵀ = 1) (hT : ∀ y : c → R, ∃ x, ρ *ᵥ x = 0 ∧ T *ᵥ x = y) :
    ∃ E : Matrix l c R, ρ * E = 1 ∧ T * E = 1 := by
  have := Fintype.ofFinite c
  choose Z' hZ' using hT
  set Z : Matrix l c R := of fun x i ↦ Z' (Pi.single i 1) x with hZ
  have hTZ : T * Z = 1 := by
    ext j i
    have h := congrFun (hZ' (Pi.single i 1)).2 j
    simp only [mulVec, dotProduct] at h
    simp only [Matrix.mul_apply, hZ, of_apply, h, Matrix.one_apply, Pi.single_apply]
  have hρZ : ρ * Z = 0 := by
    ext j i
    have h := congrFun (hZ' (Pi.single i 1)).1 j
    simp only [mulVec, dotProduct, Pi.zero_apply] at h
    simp only [Matrix.mul_apply, hZ, of_apply, h, Matrix.zero_apply]
  exact ⟨_, mul_add_mul_one_sub_mul_eq_one (E₀ := ρᵀ) hρ hTZ hρZ⟩

omit [Fintype f] [DecidableEq f] in
/-- **The determinant-one shears between two gauge-covariant constraints**: let
`X` (fine gauge directions), `X_c` (coarse ones), `Q_R` with `Q_R X = X_c ρ`, a potential `Λ` with
`Λ X = ρ - T`, `Q_B = Q_R - X_c Λ`, and a simultaneous right inverse `E` (`ρ E = T E = 1`). Then
`V = 1 - X E Λ` and `Φ = 1 - E (ρ - T)` have determinant `1` (`det (1 - A B) = det (1 - B A)` with
`Λ X E = (ρ - T) E = 0`), and `Q_R V = Q_B`, `V X = X Φ`, `ρ Φ = T`: the substitution `x ↦ V x`
carries the fibres of `Q_B` onto those of `Q_R` with unit Jacobian and moves the gauge directions
by `Φ`. -/
theorem det_one_sub_mul_mul_eq_one_and {X : Matrix e l R} {Xc : Matrix f c R}
    {QR QB : Matrix f e R} {ρ T : Matrix c l R} {Λ : Matrix c e R} {E : Matrix l c R}
    (hQX : QR * X = Xc * ρ) (hΛX : Λ * X = ρ - T) (hQB : QB = QR - Xc * Λ) (hρE : ρ * E = 1)
    (hTE : T * E = 1) :
    (1 - X * E * Λ).det = 1 ∧ (1 - E * (ρ - T)).det = 1 ∧ QR * (1 - X * E * Λ) = QB ∧
      (1 - X * E * Λ) * X = X * (1 - E * (ρ - T)) ∧ ρ * (1 - E * (ρ - T)) = T := by
  have hdiff : (ρ - T) * E = 0 := by rw [Matrix.sub_mul, hρE, hTE, sub_self]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [det_one_sub_mul_comm (X * E) Λ, ← Matrix.mul_assoc, hΛX, hdiff, sub_zero, det_one]
  · rw [det_one_sub_mul_comm E (ρ - T), hdiff, sub_zero, det_one]
  · rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQX,
      Matrix.mul_assoc Xc, hρE, Matrix.mul_one, hQB]
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
      hΛX]
  · rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hρE, Matrix.one_mul, sub_sub_cancel]

omit [DecidableEq l] in
/-- **The constrained Gaussian normaliser is unchanged by the shear**: for a symmetric
form `A` invariant along the gauge directions (`A X = 0`), a slice `S_R`, and the data of
`det_one_sub_mul_mul_eq_one_and`, the normaliser of `A + S_Bᵀ S_B` along `Q_B`, `S_B = S_R V`,
equals that of `A + S_Rᵀ S_R` along `Q_R` (`logConstrainedGaussian_transpose_mul_mul` with
`det V = 1`): every determinant and coarea factor is retained, not only the gauge kernels. -/
theorem logConstrainedGaussian_shear {s : Type*} [Fintype s] {X : Matrix e l ℝ} {Xc : Matrix f c ℝ}
    {QR QB : Matrix f e ℝ} {ρ T : Matrix c l ℝ} {Λ : Matrix c e ℝ} {E : Matrix l c ℝ}
    {A : Matrix e e ℝ} {SR : Matrix s e ℝ} (hA : Aᵀ = A) (hAX : A * X = 0)
    (hQX : QR * X = Xc * ρ) (hΛX : Λ * X = ρ - T) (hQB : QB = QR - Xc * Λ) (hρE : ρ * E = 1)
    (hTE : T * E = 1) (hQ : IsUnit (QR * QRᵀ).det) (hPQ : IsUnit (A + SRᵀ * SR + QRᵀ * QR).det)
    (hC : IsUnit (compression (kernelProj QR) (A + SRᵀ * SR)).det) :
    logConstrainedGaussian (A + (SR * (1 - X * E * Λ))ᵀ * (SR * (1 - X * E * Λ))) QB =
      logConstrainedGaussian (A + SRᵀ * SR) QR := by
  classical
  obtain ⟨hV, -, hQV, -, -⟩ := det_one_sub_mul_mul_eq_one_and hQX hΛX hQB hρE hTE
  have hAV : A * (1 - X * E * Λ) = A := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAX,
      Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  have hVA : (1 - X * E * Λ)ᵀ * A = A := by
    calc (1 - X * E * Λ)ᵀ * A = (1 - X * E * Λ)ᵀ * Aᵀ := by rw [hA]
      _ = (A * (1 - X * E * Λ))ᵀ := (transpose_mul _ _).symm
      _ = A := by rw [hAV, hA]
  have hsub : (1 - X * E * Λ)ᵀ * (A + SRᵀ * SR) * (1 - X * E * Λ) =
      A + (SR * (1 - X * E * Λ))ᵀ * (SR * (1 - X * E * Λ)) := by
    rw [Matrix.mul_add, Matrix.add_mul, hVA, hAV, transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [← hsub, ← hQV, logConstrainedGaussian_transpose_mul_mul (by rw [hV]; exact isUnit_one) hQ hPQ
      hC,
    hV, abs_one, Real.log_one, sub_zero]

end Shear

section Gram

variable {α : Type*} [Field α]

/-- **`det (M N) = det (N M)` for rectangular factors of square cardinality**: for
`M : Matrix n p`, `N : Matrix p n` and `p ≃ n` (reindex along the equivalence and use
`Matrix.det_mul_comm`; `Matrix.det_comm'` asks for a two-sided inverse instead). -/
theorem det_mul_comm_of_equiv {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    [DecidableEq p] (e : p ≃ n) (M : Matrix n p α) (N : Matrix p n α) :
    (M * N).det = (N * M).det := by
  have h1 : M.submatrix id e.symm * N.submatrix e.symm id = M * N := by
    rw [submatrix_mul_equiv, submatrix_id_id]
  have h2 : N.submatrix e.symm id * M.submatrix id e.symm = (N * M).submatrix e.symm e.symm :=
    (submatrix_mul N M e.symm id e.symm Function.bijective_id).symm
  rw [← h1, det_mul_comm (M.submatrix id e.symm), h2, det_submatrix_equiv_self]

/-- **The coordinate isometries of a partition of the sites**: for `e : g ⊕ c ≃ l`, the matrices
`C_R x j = [e (inl j) = x]` and `ρ i x = [e (inr i) = x]` have `C_Rᵀ C_R = 1`, `ρ ρᵀ = 1` and
`ρ C_R = 0`: `[C_R | ρᵀ]` is the permutation matrix of `e` (the orthogonality hypotheses of
`Matrix.det_transpose_mul_self_eq_of_mul_eq`). -/
theorem transpose_mul_self_eq_one_and_of_sum_equiv {R : Type*} [Semiring R] {g c l : Type*}
    [Fintype l] [DecidableEq g] [DecidableEq c] [DecidableEq l] (e : g ⊕ c ≃ l) {CR : Matrix l g R}
    {ρ : Matrix c l R} (hCR : ∀ x j, CR x j = if e (Sum.inl j) = x then 1 else 0)
    (hρ : ∀ i x, ρ i x = if e (Sum.inr i) = x then 1 else 0) :
    CRᵀ * CR = 1 ∧ ρ * ρᵀ = 1 ∧ ρ * CR = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext j j'
    simp only [Matrix.mul_apply, transpose_apply, hCR, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Sum.inl_injective (e.injective h1)).symm h2
    · exact (h1 (by rw [h2])).elim
    · rfl
  · ext i i'
    simp only [Matrix.mul_apply, transpose_apply, hρ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Sum.inr_injective (e.injective h1)).symm h2
    · exact (h1 (by rw [h2])).elim
    · rfl
  · ext i j
    simp only [Matrix.mul_apply, hρ, hCR, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Matrix.zero_apply]
    exact ite_eq_right_iff.2 fun h ↦ (Sum.inl_ne_inr (e.injective h)).elim

/-- **The Gram determinant of a transported kernel basis, general form**: let `ρ Φ = T`,
`Φ C_B = C_R`, `ρ C_R = 0` and `g ⊕ c ≃ l`. Then
`det (C_Bᵀ C_B) det (T Tᵀ) · (det Φ)² det (C_Rᵀ C_R) det (ρ ρᵀ) = (det (C_Rᵀ C_R) det (T Tᵀ))²`:
with the columns `U = [C_B | Tᵀ]` and `O = [C_R | ρᵀ]` both Gram matrices `Uᵀ U`, `Oᵀ O` are block
diagonal (`T C_B = 0`) and `Oᵀ Φ U` is block upper triangular with the diagonal blocks
`C_Rᵀ C_R`, `T Tᵀ`. -/
theorem det_transpose_mul_self_mul_det_eq_of_mul_eq {g c l : Type*} [Fintype g] [Fintype c]
    [Fintype l] [DecidableEq g] [DecidableEq c] [DecidableEq l] (e : g ⊕ c ≃ l)
    {ρ T : Matrix c l α} {Φ : Matrix l l α} {CR CB : Matrix l g α} (hρΦ : ρ * Φ = T)
    (hΦC : Φ * CB = CR) (hρC : ρ * CR = 0) :
    (CBᵀ * CB).det * (T * Tᵀ).det * (Φ.det ^ 2 * ((CRᵀ * CR).det * (ρ * ρᵀ).det)) =
      ((CRᵀ * CR).det * (T * Tᵀ).det) ^ 2 := by
  have hTC : T * CB = 0 := by rw [← hρΦ, Matrix.mul_assoc, hΦC, hρC]
  have hCT : CBᵀ * Tᵀ = 0 := by rw [← transpose_mul, hTC, transpose_zero]
  have hCρ : CRᵀ * ρᵀ = 0 := by rw [← transpose_mul, hρC, transpose_zero]
  set U : Matrix l (g ⊕ c) α := fromCols CB Tᵀ with hU
  set O : Matrix l (g ⊕ c) α := fromCols CR ρᵀ with hO
  have hUU : Uᵀ * U = fromBlocks (CBᵀ * CB) 0 0 (T * Tᵀ) := by
    rw [hU, transpose_fromCols, transpose_transpose, fromRows_mul_fromCols, hTC, hCT]
  have hOO : Oᵀ * O = fromBlocks (CRᵀ * CR) 0 0 (ρ * ρᵀ) := by
    rw [hO, transpose_fromCols, transpose_transpose, fromRows_mul_fromCols, hρC, hCρ]
  have hM : Oᵀ * Φ * U = fromBlocks (CRᵀ * CR) (CRᵀ * Φ * Tᵀ) 0 (T * Tᵀ) := by
    rw [hO, hU, transpose_fromCols, transpose_transpose, fromRows_mul, fromRows_mul_fromCols,
      Matrix.mul_assoc CRᵀ Φ CB, hΦC, hρΦ, hTC]
  have hdetM : (Oᵀ * Φ * U).det = (CRᵀ * CR).det * (T * Tᵀ).det := by
    rw [hM, det_fromBlocks_zero₂₁]
  have hsq : (Oᵀ * Φ * U).det ^ 2 = (Uᵀ * U).det * (Φ.det ^ 2 * (Oᵀ * O).det) := by
    have h1 : (Oᵀ * Φ * U)ᵀ * (Oᵀ * Φ * U) = Uᵀ * (Φᵀ * (O * Oᵀ) * Φ) * U := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    have h2 := congrArg det h1
    rw [det_mul, det_transpose, det_transpose_mul_mul_eq e U, det_mul, det_mul, det_transpose,
      det_mul_comm_of_equiv e O Oᵀ] at h2
    rw [sq, h2]
    ring
  rw [← hdetM, hsq, hUU, hOO, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁]

/-- **The coarea factor of the shear**: for `[C_R | ρᵀ]` orthogonal
(`C_Rᵀ C_R = 1`, `ρ ρᵀ = 1`, `ρ C_R = 0`), a site shear `Φ` of determinant one with `ρ Φ = T`,
`T Tᵀ` invertible and `g ⊕ c ≃ l`, the basis `C_B` of `ker T` with `Φ C_B = C_R` has the Gram
determinant `det (C_Bᵀ C_B) = det (T Tᵀ)`. Replacing the constraint `ρ` of the gauge functions by
`T` changes the coarea normalisation of the residual gauge directions by this factor, which the
equality of the gauge kernels does not see. -/
theorem det_transpose_mul_self_eq_of_mul_eq {g c l : Type*} [Fintype g] [Fintype c]
    [Fintype l] [DecidableEq g] [DecidableEq c] [DecidableEq l] (e : g ⊕ c ≃ l)
    {ρ T : Matrix c l α} {Φ : Matrix l l α} {CR CB : Matrix l g α} (hρΦ : ρ * Φ = T)
    (hΦC : Φ * CB = CR) (hρC : ρ * CR = 0) (hCR : CRᵀ * CR = 1) (hρ : ρ * ρᵀ = 1)
    (hΦ : Φ.det = 1) (hT : IsUnit (T * Tᵀ).det) :
    (CBᵀ * CB).det = (T * Tᵀ).det := by
  have h := det_transpose_mul_self_mul_det_eq_of_mul_eq e hρΦ hΦC hρC
  simp only [hCR, hρ, hΦ, det_one, one_pow, one_mul, mul_one] at h
  rw [sq] at h
  exact mul_right_cancel₀ hT.ne_zero h

/-- **The determinant of the square of a form on the kernel of a constraint** (the Landau ghost
identity, general form): for a basis `C` of `ker T` (`T C = 0`, `Cᵀ C`, `T Tᵀ`
invertible, `g ⊕ c ≃ l`), any `Δ` and `a` with `P = Δ + a Tᵀ T` invertible,
`det (Cᵀ Δ² C) det (T Tᵀ) = det P² det (Cᵀ C) det (T P⁻² Tᵀ)`:
`Matrix.det_transpose_mul_mul_mul_det_eq` at `P²`, with `P C = Δ C` and `Cᵀ P = Cᵀ Δ`. The left
side does not depend on `a`; only the product of the site and ghost determinants does not. -/
theorem det_transpose_mul_mul_self_mul_mul_det_eq {g c l : Type*} [Fintype g] [Fintype c]
    [Fintype l] [DecidableEq g] [DecidableEq c] [DecidableEq l] (e : g ⊕ c ≃ l)
    {C : Matrix l g α} {T : Matrix c l α} (hTC : T * C = 0) (hC : IsUnit (Cᵀ * C).det)
    (hT : IsUnit (T * Tᵀ).det) {Δ : Matrix l l α} {a : α}
    (hP : IsUnit (Δ + a • (Tᵀ * T)).det) :
    (Cᵀ * (Δ * Δ) * C).det * (T * Tᵀ).det =
      (Δ + a • (Tᵀ * T)).det ^ 2 * (Cᵀ * C).det *
        (T * ((Δ + a • (Tᵀ * T))⁻¹ * (Δ + a • (Tᵀ * T))⁻¹) * Tᵀ).det := by
  set P := Δ + a • (Tᵀ * T) with hPdef
  have hCT : Cᵀ * Tᵀ = 0 := by rw [← transpose_mul, hTC, transpose_zero]
  have hPC : P * C = Δ * C := by
    simp only [hPdef, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hTC, Matrix.mul_zero,
      smul_zero, add_zero]
  have hCP : Cᵀ * P = Cᵀ * Δ := by
    simp only [hPdef, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hCT, Matrix.zero_mul,
      smul_zero, add_zero]
  have hPP : IsUnit (P * P).det := by
    rw [det_mul]
    exact hP.mul hP
  have h1 : Cᵀ * (P * P) * C = Cᵀ * (Δ * Δ) * C := by
    calc Cᵀ * (P * P) * C = Cᵀ * P * (P * C) := by simp only [Matrix.mul_assoc]
      _ = Cᵀ * Δ * (Δ * C) := by rw [hCP, hPC]
      _ = Cᵀ * (Δ * Δ) * C := by simp only [Matrix.mul_assoc]
  have h := det_transpose_mul_mul_mul_det_eq e hTC hC hT hPP
  rw [h1, Matrix.mul_inv_rev, det_mul P P] at h
  rw [h, sq]

/-- **The Landau ghost factor** (determinant form): for a basis `C` of `ker T` with the
coarea factor of the shear, `det (Cᵀ C) = det (T Tᵀ)`
(`Matrix.det_transpose_mul_self_eq_of_mul_eq`), a symmetric `Δ` and `P_s = Δ + a Tᵀ T` invertible,
the ghost operator `K_s = T P_s⁻² Tᵀ` is positive definite and
`½ log det (Cᵀ Δ² C) = log det P_s + ½ log det K_s`. -/
theorem log_det_transpose_mul_mul_self_mul_eq {g c l : Type*} [Fintype g] [Fintype c]
    [Fintype l] [DecidableEq g] [DecidableEq c] [DecidableEq l] (e : g ⊕ c ≃ l)
    {C : Matrix l g ℝ} {T : Matrix c l ℝ} (hTC : T * C = 0) (hT : IsUnit (T * Tᵀ).det)
    (hCT : (Cᵀ * C).det = (T * Tᵀ).det) {Δ : Matrix l l ℝ} (hΔ : Δᵀ = Δ) {a : ℝ}
    (hP : IsUnit (Δ + a • (Tᵀ * T)).det) :
    (T * ((Δ + a • (Tᵀ * T))⁻¹ * (Δ + a • (Tᵀ * T))⁻¹) * Tᵀ).PosDef ∧
      Real.log (Cᵀ * (Δ * Δ) * C).det / 2 = Real.log (Δ + a • (Tᵀ * T)).det +
        Real.log (T * ((Δ + a • (Tᵀ * T))⁻¹ * (Δ + a • (Tᵀ * T))⁻¹) * Tᵀ).det / 2 := by
  have hC : IsUnit (Cᵀ * C).det := by
    rw [hCT]
    exact hT
  have h := det_transpose_mul_mul_self_mul_mul_det_eq e hTC hC hT hP
  set P := Δ + a • (Tᵀ * T) with hPdef
  have hPt : Pᵀ = P := by
    rw [hPdef, transpose_add, transpose_smul, transpose_mul, transpose_transpose, hΔ]
  have hB : Function.Injective (P⁻¹ * Tᵀ).mulVec := fun x y hxy ↦ by
    have hL : (T * Tᵀ)⁻¹ * T * P * (P⁻¹ * Tᵀ) = 1 := by
      calc (T * Tᵀ)⁻¹ * T * P * (P⁻¹ * Tᵀ) = (T * Tᵀ)⁻¹ * T * (P * P⁻¹) * Tᵀ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [mul_nonsing_inv P hP, Matrix.mul_one, Matrix.mul_assoc, nonsing_inv_mul _ hT]
    have h' := congrArg (((T * Tᵀ)⁻¹ * T * P) *ᵥ ·) hxy
    simp only [mulVec_mulVec, hL, one_mulVec] at h'
    exact h'
  have hK : (T * (P⁻¹ * P⁻¹) * Tᵀ).PosDef := by
    have h2 := PosDef.one.conjTranspose_mul_mul_same hB
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      transpose_nonsing_inv, hPt, Matrix.mul_one] at h2
    simp only [Matrix.mul_assoc] at h2 ⊢
    exact h2
  refine ⟨hK, ?_⟩
  have h3 : (Cᵀ * (Δ * Δ) * C).det = P.det ^ 2 * (T * (P⁻¹ * P⁻¹) * Tᵀ).det := by
    refine mul_right_cancel₀ hT.ne_zero ?_
    rw [h, hCT]
    ring
  rw [h3, Real.log_mul (pow_ne_zero 2 hP.ne_zero) hK.det_pos.ne', Real.log_pow]
  push_cast
  ring

/-- **The gauge derivative is injective on the kernel of the corrected average**: with
the shear data (`Λ X = ρ - T`, `ρ E = T E = 1`), `[C_R | ρᵀ]` orthogonal (`g ⊕ c ≃ l`) and an axial
slice `σ` with `σ X C_R` invertible, `X χ = 0` and `T χ = 0` force `χ = 0`: `Φ χ ∈ ker ρ` is
`C_R w`, `X C_R w = X Φ χ = V X χ = 0`, so `w = 0`. With `a > 0`, `P_s = Xᵀ X + a Tᵀ T` is then
positive definite (`Matrix.posDef_transpose_mul_add_smul_transpose_mul`). -/
theorem eq_zero_of_mulVec_eq_zero_of_shear {e l c g : Type*} [Fintype e] [Fintype l] [Finite c]
    [Fintype g] [DecidableEq c] [DecidableEq g] (eg : g ⊕ c ≃ l)
    {X : Matrix e l α} {ρ T : Matrix c l α} {Λ : Matrix c e α} {E : Matrix l c α}
    {CR : Matrix l g α} {σ : Matrix g e α} (hΛX : Λ * X = ρ - T) (hρE : ρ * E = 1)
    (hTE : T * E = 1) (hρC : ρ * CR = 0) (hCR : CRᵀ * CR = 1) (hρ : ρ * ρᵀ = 1)
    (hσ : IsUnit (σ * (X * CR)).det) {χ : l → α} (hXχ : X *ᵥ χ = 0) (hTχ : T *ᵥ χ = 0) :
    χ = 0 := by
  classical
  have := Fintype.ofFinite c
  have hO : CR * CRᵀ + ρᵀ * ρ = 1 := by
    have h := mul_inv_mul_transpose_add_eq_one eg hρC (by rw [hCR, det_one]; exact isUnit_one)
      (by rw [hρ, det_one]; exact isUnit_one)
    simpa only [hCR, hρ, inv_one, Matrix.mul_one] using h
  have hdiff : (ρ - T) * E = 0 := by rw [Matrix.sub_mul, hρE, hTE, sub_self]
  have hΦ : (1 - E * (ρ - T)).det = 1 := by
    rw [det_one_sub_mul_comm E (ρ - T), hdiff, sub_zero, det_one]
  have hρΦ : ρ * (1 - E * (ρ - T)) = T := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hρE, Matrix.one_mul, sub_sub_cancel]
  have hVX : (1 - X * E * Λ) * X = X * (1 - E * (ρ - T)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
      hΛX]
  set Φ := 1 - E * (ρ - T) with hΦdef
  have h1 : ρ *ᵥ (Φ *ᵥ χ) = 0 := by rw [mulVec_mulVec, hρΦ, hTχ]
  have h2 : Φ *ᵥ χ = CR *ᵥ (CRᵀ *ᵥ (Φ *ᵥ χ)) := by
    calc Φ *ᵥ χ = (CR * CRᵀ + ρᵀ * ρ) *ᵥ (Φ *ᵥ χ) := by rw [hO, one_mulVec]
      _ = CR *ᵥ (CRᵀ *ᵥ (Φ *ᵥ χ)) := by
          rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h1, mulVec_zero, add_zero]
  have h3 : (σ * (X * CR)) *ᵥ (CRᵀ *ᵥ (Φ *ᵥ χ)) = 0 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← h2, mulVec_mulVec χ X Φ, ← hVX, ← mulVec_mulVec,
      hXχ, mulVec_zero, mulVec_zero]
  have hw : CRᵀ *ᵥ (Φ *ᵥ χ) = 0 :=
    (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hσ))
      (h3.trans (mulVec_zero _).symm)
  have hΦχ : Φ *ᵥ χ = 0 := by rw [h2, hw, mulVec_zero]
  exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
    (by rw [hΦ]; exact isUnit_one))) (hΦχ.trans (mulVec_zero _).symm)

/-- **The basis of `ker T` transported by the shear**: with `ρ E = T E = 1` and `[C_R | ρᵀ]`
orthogonal (`g ⊕ c ≃ l`), `C_B = (1 + E (ρ - T)) C_R` has `Φ C_B = C_R` for `Φ = 1 - E (ρ - T)`
(`(E (ρ - T))² = 0`, so `Φ⁻¹ = 1 + E (ρ - T)`), `T C_B = 0`, and spans `ker T`: if `T μ = 0` then
`ρ Φ μ = 0`, so `Φ μ = C_R C_Rᵀ Φ μ` and `μ = C_B (C_Rᵀ Φ μ)`. -/
theorem exists_kernelBasis_of_shear {l c g : Type*} [Fintype l]
    [Fintype c] [Fintype g] [DecidableEq l] [DecidableEq c] [DecidableEq g] (eg : g ⊕ c ≃ l)
    {ρ T : Matrix c l α} {E : Matrix l c α} {CR : Matrix l g α} (hρE : ρ * E = 1)
    (hTE : T * E = 1) (hρC : ρ * CR = 0) (hCR : CRᵀ * CR = 1) (hρ : ρ * ρᵀ = 1) :
    ∃ CB : Matrix l g α, (1 - E * (ρ - T)) * CB = CR ∧ T * CB = 0 ∧
      ∀ μ, T *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ := by
  have hdiff : (ρ - T) * E = 0 := by rw [Matrix.sub_mul, hρE, hTE, sub_self]
  set N := E * (ρ - T) with hN
  have hNN : N * N = 0 := by
    rw [hN, Matrix.mul_assoc, ← Matrix.mul_assoc (ρ - T), hdiff, Matrix.zero_mul, Matrix.mul_zero]
  have hinv : (1 - N) * (1 + N) = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hNN, add_zero,
      add_sub_cancel_right]
  have hinv' : (1 + N) * (1 - N) = 1 := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hNN, sub_zero,
      sub_add_cancel]
  have hρΦ : ρ * (1 - N) = T := by
    rw [hN, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hρE, Matrix.one_mul, sub_sub_cancel]
  have hO : CR * CRᵀ + ρᵀ * ρ = 1 := by
    have h := mul_inv_mul_transpose_add_eq_one eg hρC (by rw [hCR, det_one]; exact isUnit_one)
      (by rw [hρ, det_one]; exact isUnit_one)
    simpa only [hCR, hρ, inv_one, Matrix.mul_one] using h
  refine ⟨(1 + N) * CR, ?_, ?_, fun μ hμ ↦ ⟨CRᵀ *ᵥ ((1 - N) *ᵥ μ), ?_⟩⟩
  · rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  · calc T * ((1 + N) * CR) = ρ * (1 - N) * ((1 + N) * CR) := by rw [hρΦ]
      _ = ρ * CR := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - N), hinv, Matrix.one_mul]
      _ = 0 := hρC
  · have h1 : ρ *ᵥ ((1 - N) *ᵥ μ) = 0 := by rw [mulVec_mulVec, hρΦ, hμ]
    have h2 : (1 - N) *ᵥ μ = CR *ᵥ (CRᵀ *ᵥ ((1 - N) *ᵥ μ)) := by
      calc (1 - N) *ᵥ μ = (CR * CRᵀ + ρᵀ * ρ) *ᵥ ((1 - N) *ᵥ μ) := by rw [hO, one_mulVec]
        _ = CR *ᵥ (CRᵀ *ᵥ ((1 - N) *ᵥ μ)) := by
          rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h1, mulVec_zero, add_zero]
    calc ((1 + N) * CR) *ᵥ (CRᵀ *ᵥ ((1 - N) *ᵥ μ))
        = (1 + N) *ᵥ (CR *ᵥ (CRᵀ *ᵥ ((1 - N) *ᵥ μ))) := (mulVec_mulVec _ _ _).symm
      _ = (1 + N) *ᵥ ((1 - N) *ᵥ μ) := by rw [← h2]
      _ = μ := by rw [mulVec_mulVec, hinv', one_mulVec]

/-- **The Faddeev–Popov determinant of a Landau slice**: for `K = Xᵀ X C` with `Kᵀ K` invertible,
every slice `σ` with `σᵀ σ = X R Xᵀ`, `R = K (Kᵀ K)⁻¹ Kᵀ` (the orthogonal projection onto the range
of `K`), has `det (σ X C)² = det (Kᵀ K)`: `(σ X C)ᵀ (σ X C) = Kᵀ R K = Kᵀ K`. -/
theorem det_mul_mul_sq_eq_of_transpose_mul_self_eq {e l g : Type*} [Fintype e] [Fintype l]
    [Fintype g] [DecidableEq g] {X : Matrix e l α} {C : Matrix l g α} {σ : Matrix g e α}
    (hK : IsUnit ((Xᵀ * X * C)ᵀ * (Xᵀ * X * C)).det)
    (hσ : σᵀ * σ = X * (Xᵀ * X * C * ((Xᵀ * X * C)ᵀ * (Xᵀ * X * C))⁻¹ * (Xᵀ * X * C)ᵀ) * Xᵀ) :
    (σ * (X * C)).det ^ 2 = ((Xᵀ * X * C)ᵀ * (Xᵀ * X * C)).det := by
  set K := Xᵀ * X * C with hKdef
  have hCK : (X * C)ᵀ * X = Kᵀ := by
    simp only [hKdef, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hXK : Xᵀ * (X * C) = K := by rw [hKdef, Matrix.mul_assoc]
  have h1 : (σ * (X * C))ᵀ * (σ * (X * C)) = Kᵀ * K * (Kᵀ * K)⁻¹ * (Kᵀ * K) := by
    calc (σ * (X * C))ᵀ * (σ * (X * C)) = (X * C)ᵀ * (σᵀ * σ) * (X * C) := by
          rw [transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = (X * C)ᵀ * X * (K * (Kᵀ * K)⁻¹ * Kᵀ) * (Xᵀ * (X * C)) := by
          rw [hσ]
          simp only [Matrix.mul_assoc]
      _ = Kᵀ * K * (Kᵀ * K)⁻¹ * (Kᵀ * K) := by
          rw [hCK, hXK]
          simp only [Matrix.mul_assoc]
  rw [mul_nonsing_inv (Kᵀ * K) hK, Matrix.one_mul] at h1
  have h2 := congrArg det h1
  rw [det_mul (σ * (X * C))ᵀ, det_transpose] at h2
  rw [sq]
  exact h2

end Gram

section Landau

/-- **The shear with its hypotheses at the corrected constraint**: the conclusion of
`Matrix.logConstrainedGaussian_shear`, `log Z(A + S_Bᵀ S_B, Q_B) = log Z(A + S_Rᵀ S_R, Q_R)`,
`S_B = S_R V`, from the nondegeneracy of `A + S_Bᵀ S_B` on `ker Q_B` and of
`A + S_Bᵀ S_B + Q_Bᵀ Q_B` instead of the corresponding hypotheses at `Q_R`: the change of
variables by `V⁻¹`
(`Q_B V⁻¹ = Q_R`, `V⁻ᵀ A V⁻¹ = A`, `det V⁻¹ = 1`). -/
theorem logConstrainedGaussian_shear_of_target {e l f c s : Type*} [Fintype e] [Fintype l]
    [Fintype f] [Fintype c] [Fintype s] [DecidableEq e] [DecidableEq f] [DecidableEq c]
    {X : Matrix e l ℝ} {Xc : Matrix f c ℝ} {QR QB : Matrix f e ℝ} {ρ T : Matrix c l ℝ}
    {Λ : Matrix c e ℝ} {E : Matrix l c ℝ} {A : Matrix e e ℝ} {SR : Matrix s e ℝ} (hA : Aᵀ = A)
    (hAX : A * X = 0) (hQX : QR * X = Xc * ρ) (hΛX : Λ * X = ρ - T) (hQB : QB = QR - Xc * Λ)
    (hρE : ρ * E = 1) (hTE : T * E = 1) (hQ : IsUnit (QB * QBᵀ).det)
    (hPQ : IsUnit (A + (SR * (1 - X * E * Λ))ᵀ * (SR * (1 - X * E * Λ)) + QBᵀ * QB).det)
    (hC : IsUnit (compression (kernelProj QB)
      (A + (SR * (1 - X * E * Λ))ᵀ * (SR * (1 - X * E * Λ)))).det) :
    logConstrainedGaussian (A + (SR * (1 - X * E * Λ))ᵀ * (SR * (1 - X * E * Λ))) QB =
      logConstrainedGaussian (A + SRᵀ * SR) QR := by
  classical
  obtain ⟨hV, -, hQV, -, -⟩ := det_one_sub_mul_mul_eq_one_and hQX hΛX hQB hρE hTE
  set V := 1 - X * E * Λ with hVdef
  have hVu : IsUnit V.det := by
    rw [hV]
    exact isUnit_one
  have hAV : A * V = A := by
    rw [hVdef, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAX,
      Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  have hAVi : A * V⁻¹ = A := by
    calc A * V⁻¹ = A * V * V⁻¹ := by rw [hAV]
      _ = A := mul_nonsing_inv_cancel_right V A hVu
  have hViA : V⁻¹ᵀ * A = A := by
    calc V⁻¹ᵀ * A = V⁻¹ᵀ * Aᵀ := by rw [hA]
      _ = (A * V⁻¹)ᵀ := (transpose_mul _ _).symm
      _ = A := by rw [hAVi, hA]
  have hSV : SR * V * V⁻¹ = SR := mul_nonsing_inv_cancel_right V SR hVu
  have h2 : V⁻¹ᵀ * ((SR * V)ᵀ * (SR * V)) * V⁻¹ = SRᵀ * SR := by
    calc V⁻¹ᵀ * ((SR * V)ᵀ * (SR * V)) * V⁻¹ = (SR * V * V⁻¹)ᵀ * (SR * V * V⁻¹) := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = SRᵀ * SR := by rw [hSV]
  have hsub : V⁻¹ᵀ * (A + (SR * V)ᵀ * (SR * V)) * V⁻¹ = A + SRᵀ * SR := by
    rw [Matrix.mul_add, Matrix.add_mul, hViA, hAVi, h2]
  have hQ' : QB * V⁻¹ = QR := by
    rw [← hQV, mul_nonsing_inv_cancel_right V QR hVu]
  have hVi : IsUnit V⁻¹.det := isUnit_nonsing_inv_det V hVu
  rw [← hsub, ← hQ', logConstrainedGaussian_transpose_mul_mul hVi hQ hPQ hC, det_nonsing_inv, hV,
    Ring.inverse_one, abs_one, Real.log_one, sub_zero]

/-- **The positivity of a sliced form passes from the corrected to the root constraint**: with
the shear data, if `A + S_Bᵀ S_B + Q_Bᵀ Q_B` is positive definite (`S_B = S_R V`), so is
`A + S_Rᵀ S_R + Q_Rᵀ Q_R`: it is `V⁻ᵀ (A + S_Bᵀ S_B + Q_Bᵀ Q_B) V⁻¹` (`Vᵀ A V = A`,
`Q_R V = Q_B`). -/
theorem posDef_add_transpose_mul_self_add_of_shear {e l f c s : Type*} [Fintype e] [Fintype l]
    [Fintype f] [Fintype c] [Fintype s] [DecidableEq e] [DecidableEq c] {X : Matrix e l ℝ}
    {Xc : Matrix f c ℝ} {QR QB : Matrix f e ℝ} {ρ T : Matrix c l ℝ} {Λ : Matrix c e ℝ}
    {E : Matrix l c ℝ} {A : Matrix e e ℝ} {SR : Matrix s e ℝ} (hA : Aᵀ = A) (hAX : A * X = 0)
    (hQX : QR * X = Xc * ρ) (hΛX : Λ * X = ρ - T) (hQB : QB = QR - Xc * Λ) (hρE : ρ * E = 1)
    (hTE : T * E = 1)
    (hPD : (A + (SR * (1 - X * E * Λ))ᵀ * (SR * (1 - X * E * Λ)) + QBᵀ * QB).PosDef) :
    (A + SRᵀ * SR + QRᵀ * QR).PosDef := by
  classical
  obtain ⟨hV, -, hQV, -, -⟩ := det_one_sub_mul_mul_eq_one_and hQX hΛX hQB hρE hTE
  set V := 1 - X * E * Λ with hVdef
  have hVu : IsUnit V.det := by
    rw [hV]
    exact isUnit_one
  have hAV : A * V = A := by
    rw [hVdef, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAX,
      Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  have hVA : Vᵀ * A = A := by
    calc Vᵀ * A = Vᵀ * Aᵀ := by rw [hA]
      _ = (A * V)ᵀ := (transpose_mul _ _).symm
      _ = A := by rw [hAV, hA]
  set M := A + SRᵀ * SR + QRᵀ * QR with hM
  have hcong : Vᵀ * M * V = A + (SR * V)ᵀ * (SR * V) + (QR * V)ᵀ * (QR * V) := by
    rw [hM, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hVA, hAV]
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [← hQV, ← hcong] at hPD
  have hinj : Function.Injective V⁻¹.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_nonsing_inv_det V hVu))
  have h := hPD.conjTranspose_mul_mul_same hinj
  rw [conjTranspose_eq_transpose_of_trivial] at h
  have h1 : V⁻¹ᵀ * Vᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv V hVu, transpose_one]
  have h2 : M = V⁻¹ᵀ * (Vᵀ * M * V) * V⁻¹ := by
    calc M = V⁻¹ᵀ * Vᵀ * M * (V * V⁻¹) := by
          rw [h1, mul_nonsing_inv V hVu, Matrix.one_mul, Matrix.mul_one]
      _ = V⁻¹ᵀ * (Vᵀ * M * V) * V⁻¹ := by simp only [Matrix.mul_assoc]
  rw [h2]
  exact h

end Landau

end Matrix

/-! ### Axiom guards -/

/-- info: 'Matrix.logConstrainedGaussian_transpose_mul_mul_of_isUnit' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.logConstrainedGaussian_transpose_mul_mul_of_isUnit

/-- info: 'Matrix.logConstrainedGaussian_transpose_mul_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.logConstrainedGaussian_transpose_mul_mul

/-- info: 'Matrix.mul_add_mul_one_sub_mul_eq_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_add_mul_one_sub_mul_eq_one

/-- info: 'Matrix.det_one_sub_mul_mul_eq_one_and' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.det_one_sub_mul_mul_eq_one_and

/-- info: 'Matrix.logConstrainedGaussian_shear' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.logConstrainedGaussian_shear

/-- info: 'Matrix.det_mul_comm_of_equiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.det_mul_comm_of_equiv

/-- info: 'Matrix.det_transpose_mul_self_mul_det_eq_of_mul_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.det_transpose_mul_self_mul_det_eq_of_mul_eq

/-- info: 'Matrix.det_transpose_mul_self_eq_of_mul_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.det_transpose_mul_self_eq_of_mul_eq

/-- info: 'Matrix.det_transpose_mul_mul_self_mul_mul_det_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.det_transpose_mul_mul_self_mul_mul_det_eq

/-- info: 'Matrix.log_det_transpose_mul_mul_self_mul_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.log_det_transpose_mul_mul_self_mul_eq

/-- info: 'Matrix.eq_zero_of_mulVec_eq_zero_of_shear' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.eq_zero_of_mulVec_eq_zero_of_shear

/-- info: 'Matrix.det_mul_mul_sq_eq_of_transpose_mul_self_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.det_mul_mul_sq_eq_of_transpose_mul_self_eq

/-- info: 'Matrix.logConstrainedGaussian_shear_of_target' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.logConstrainedGaussian_shear_of_target

/-- info: 'Matrix.posDef_add_transpose_mul_self_add_of_shear' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.posDef_add_transpose_mul_self_add_of_shear

/-- info: 'Matrix.transpose_mul_self_eq_one_and_of_sum_equiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.transpose_mul_self_eq_one_and_of_sum_equiv

/-- info: 'Matrix.exists_mul_eq_one_and_mul_eq_one_of_forall_exists' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_mul_eq_one_and_mul_eq_one_of_forall_exists

/-- info: 'Matrix.exists_kernelBasis_of_shear' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_kernelBasis_of_shear
