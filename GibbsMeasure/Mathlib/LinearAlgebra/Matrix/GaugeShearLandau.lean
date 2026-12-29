/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaugeShear
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TowerNormaliser
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizer
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TowerPositive
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GramProjection
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The constrained normaliser of the corrected constraint in the Landau slice

Let `Q_R`, `X_c`, `ρ`, `T`, `Λ`, `E` be the data of the determinant-one shear
(`Matrix.det_one_sub_mul_mul_eq_one_and`: `Q_R X = X_c ρ`, `Λ X = ρ - T`, `Q_B = Q_R - X_c Λ`,
`ρ E = T E = 1`), `[C_R | ρᵀ]` orthogonal and `C_B` the basis of `ker T` with `Φ C_B = C_R`. The
Landau projection of `Q_B` is `R = K (Kᵀ K)⁻¹ Kᵀ`, `K = Δ C_B`, `Δ = Xᵀ X`: the orthogonal
projection onto `Δ (ker T)` (the formula of `landauProjectionOf` with the basis `C_B`).

* `Matrix.exists_transpose_mul_self_eq_mul_mul_inv`: a Landau slice `σ_L`, `σ_Lᵀ σ_L = X R Xᵀ`,
  exists (`(Kᵀ K)⁻¹ = bᵀ b` by `CStarAlgebra.nonneg_iff_eq_star_mul_self` under `MatrixOrder`).
* `Matrix.logConstrainedGaussian_add_log_abs_det_eq_landau`: **the realised identity**: for
  every slice `σ` with `σ X C_R` invertible, `a > 0`
  and the Landau form `A + X R Xᵀ + Q_Bᵀ Q_B` positive definite,
  `log Z(A + σᵀ σ, Q_R) + log |det (σ X C_R)| = (n - m)/2 log 2π
    - ½ log det (A + X R Xᵀ + Q_Bᵀ Q_B) + ½ log det (1 + M(A + X R Xᵀ, Q_B))
    + log det P_s + ½ log det K_s`,
  `P_s = Δ + a Tᵀ T`, `K_s = T P_s⁻² Tᵀ` (the Landau ghost factors). Every Jacobian and coarea
  factor is retained: the
  shear (`det V = 1`), the coarea factor `det (C_Bᵀ C_B) = det (T Tᵀ)` and the ghost
  identity. Only the regulator weight `1` (the source form in four dimensions) is
  treated.

* `Matrix.towerLogNormaliser_eq_landau`: **the tower form**: the normaliser
  `∑_{j<k} log Z^{(j)}` of a tower whose composed constraint is `Q_R` and whose composed slice has
  `|det (σ_tot X C_R)| = 1` is the right side above.
* `Matrix.exists_landau_premises_joint`: all hypotheses together, with a basis change `Φ ≠ 1` (the
  shear `V` is `1` there and `Q_B = Q_R`).
* `Matrix.isUnit_det_landauGram_of_shear`: `Kᵀ K` is invertible under the shear data;
  `Matrix.eq_landauProjection_of_forall_fix`: the Landau projection is the unique matrix fixing
  `Δ (ker T)` and killing its orthogonal complement, and
  `Matrix.landauProjection_eq_of_forall_span`: it does not depend on the basis `C_B`;
  `Matrix.posDef_landau_of_forall_le`: a gauge-fixed coercivity gives the positivity of the
  Landau form (the hypothesis `hL`).
-/

@[expose] public section

open Matrix

namespace Matrix

open scoped MatrixOrder in
/-- **A Landau slice exists**: for every `X` and `K` there is `σ` with `σᵀ σ = X R Xᵀ`,
`R = K (Kᵀ K)⁻¹ Kᵀ`: `(Kᵀ K)⁻¹` is positive semidefinite, hence `star b * b` in the C⋆-algebra of
matrices (`CStarAlgebra.nonneg_iff_eq_star_mul_self`), and `σ = b Kᵀ Xᵀ`. -/
theorem exists_transpose_mul_self_eq_mul_mul_inv {e l g : Type*} [Fintype l] [Fintype g]
    [DecidableEq g] (X : Matrix e l ℝ) (K : Matrix l g ℝ) :
    ∃ σ : Matrix g e ℝ, σᵀ * σ = X * (K * (Kᵀ * K)⁻¹ * Kᵀ) * Xᵀ := by
  have hG : (Kᵀ * K)⁻¹.PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self K
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.inv
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.nonneg
  refine ⟨b * Kᵀ * Xᵀ, ?_⟩
  rw [hb, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- **The Gram matrix of the Landau slice is invertible**: with the shear data and `[C_R | ρᵀ]`
orthogonal (`g ⊕ c ≃ l`), `Φ C_B = C_R` and a slice `σ` with `σ X C_R` invertible,
`K = Xᵀ X C_B` has `Kᵀ K` invertible: `det (C_Bᵀ Δ² C_B) det (T Tᵀ) = det P² det (C_Bᵀ C_B) det K_s`
(`Matrix.det_transpose_mul_mul_self_mul_mul_det_eq`, `Δ = Xᵀ X`, `P = Δ + Tᵀ T`) with every factor
on the right nonzero (`P`, `K_s` positive definite, `det (C_Bᵀ C_B) = det (T Tᵀ)`). -/
theorem isUnit_det_landauGram_of_shear {e l c g : Type*} [Fintype e] [Fintype l] [Fintype c]
    [Fintype g] [DecidableEq l] [DecidableEq c] [DecidableEq g] (eg : g ⊕ c ≃ l)
    {X : Matrix e l ℝ} {ρ T : Matrix c l ℝ} {Λ : Matrix c e ℝ} {E : Matrix l c ℝ}
    {CR CB : Matrix l g ℝ} {σ : Matrix g e ℝ} (hΛX : Λ * X = ρ - T) (hρE : ρ * E = 1)
    (hTE : T * E = 1) (hρC : ρ * CR = 0) (hCR : CRᵀ * CR = 1) (hρ : ρ * ρᵀ = 1)
    (hΦC : (1 - E * (ρ - T)) * CB = CR) (hσ : IsUnit (σ * (X * CR)).det) :
    IsUnit ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB)).det := by
  have hdiff : (ρ - T) * E = 0 := by rw [Matrix.sub_mul, hρE, hTE, sub_self]
  have hΦ : (1 - E * (ρ - T)).det = 1 := by
    rw [det_one_sub_mul_comm E (ρ - T), hdiff, sub_zero, det_one]
  have hρΦ : ρ * (1 - E * (ρ - T)) = T := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hρE, Matrix.one_mul, sub_sub_cancel]
  have hT : IsUnit (T * Tᵀ).det := isUnit_det_mul_transpose_of_surjective fun v ↦
    ⟨E *ᵥ v, by rw [mulVecLin_apply, mulVec_mulVec, hTE, one_mulVec]⟩
  have hTCB : T * CB = 0 := by rw [← hρΦ, Matrix.mul_assoc, hΦC, hρC]
  have hCB : (CBᵀ * CB).det = (T * Tᵀ).det :=
    det_transpose_mul_self_eq_of_mul_eq eg hρΦ hΦC hρC hCR hρ hΦ hT
  have hPpd : (Xᵀ * X + (1 : ℝ) • (Tᵀ * T)).PosDef :=
    posDef_transpose_mul_add_smul_transpose_mul (D := X) (T := T)
      (fun χ hXχ hTχ ↦ eq_zero_of_mulVec_eq_zero_of_shear eg hΛX hρE hTE hρC hCR hρ hσ hXχ hTχ)
      one_pos
  have hPu : IsUnit (Xᵀ * X + (1 : ℝ) • (Tᵀ * T)).det := hPpd.det_pos.ne'.isUnit
  have hΔ : (Xᵀ * X)ᵀ = Xᵀ * X := by rw [transpose_mul, transpose_transpose]
  have hgh := log_det_transpose_mul_mul_self_mul_eq eg hTCB hT hCB hΔ hPu
  have hGK : (Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB) = CBᵀ * (Xᵀ * X * (Xᵀ * X)) * CB := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hC : IsUnit (CBᵀ * CB).det := by
    rw [hCB]
    exact hT
  have h := det_transpose_mul_mul_self_mul_mul_det_eq eg hTCB hC hT hPu
  rw [hGK]
  refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
  rw [h0, zero_mul] at h
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hPu.ne_zero) hC.ne_zero) hgh.1.det_pos.ne'
    h.symm

/-- **The realised normaliser in the Landau slice of the corrected constraint**. Let
`Q_R X = X_c ρ`, `Λ X = ρ - T`, `Q_B = Q_R - X_c Λ`, `ρ E = T E = 1` (the data of
`Matrix.det_one_sub_mul_mul_eq_one_and`), `A` symmetric with `A X = 0`, `[C_R | ρᵀ]` orthogonal
(`g ⊕ c ≃ l`), `C_B` the basis of `ker T` with `Φ C_B = C_R` (`Φ = 1 - E (ρ - T)`), `Q_R`
surjective, `σ` a slice with `σ X C_R` invertible, `a > 0`, and the Landau form
`A + X R Xᵀ + Q_Bᵀ Q_B` positive definite, `R = K (Kᵀ K)⁻¹ Kᵀ`, `K = Xᵀ X C_B`. Then
`log Z(A + σᵀ σ, Q_R) + log |det (σ X C_R)| = (n - m)/2 log 2π
  - ½ log det (A + X R Xᵀ + Q_Bᵀ Q_B) + ½ log det (1 + M(A + X R Xᵀ, Q_B))
  + log det P_s + ½ log det K_s`,
`P_s = Xᵀ X + a Tᵀ T`, `K_s = T P_s⁻² Tᵀ`; and the root form `A + σᵀ σ + Q_Rᵀ Q_R` is positive
definite. Proof: the Faddeev–Popov identity on `Q_B` between a
Landau slice (`Matrix.exists_transpose_mul_self_eq_mul_mul_inv`) and `σ V`
(`Matrix.logConstrainedGaussian_add_log_abs_det_eq`), the shear
(`Matrix.logConstrainedGaussian_shear_of_target`), the regulated form
(`Matrix.logConstrainedGaussian_eq_sub_log_det_add_of_posDef`), the Landau slice determinant
(`Matrix.det_mul_mul_sq_eq_of_transpose_mul_self_eq`) and the ghost
(`Matrix.log_det_transpose_mul_mul_self_mul_eq` with the coarea factor
`det (C_Bᵀ C_B) = det (T Tᵀ)`). -/
theorem logConstrainedGaussian_add_log_abs_det_eq_landau {e l f c g : Type*} [Fintype e]
    [Fintype l] [Fintype f] [Fintype c] [Fintype g] [DecidableEq e] [DecidableEq l]
    [DecidableEq f] [DecidableEq c] [DecidableEq g] (eg : g ⊕ c ≃ l) {X : Matrix e l ℝ}
    {Xc : Matrix f c ℝ} {QR QB : Matrix f e ℝ} {ρ T : Matrix c l ℝ} {Λ : Matrix c e ℝ}
    {E : Matrix l c ℝ} {CR CB : Matrix l g ℝ} {A : Matrix e e ℝ} {σ : Matrix g e ℝ} {a : ℝ}
    (ha : 0 < a) (hA : Aᵀ = A) (hAX : A * X = 0) (hQX : QR * X = Xc * ρ)
    (hΛX : Λ * X = ρ - T) (hQB : QB = QR - Xc * Λ) (hρE : ρ * E = 1) (hTE : T * E = 1)
    (hρC : ρ * CR = 0) (hCR : CRᵀ * CR = 1) (hρ : ρ * ρᵀ = 1)
    (hΦC : (1 - E * (ρ - T)) * CB = CR) (hQ : IsUnit (QR * QRᵀ).det)
    (hσ : IsUnit (σ * (X * CR)).det)
    (hL : (A + X * (Xᵀ * X * CB * ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB))⁻¹ * (Xᵀ * X * CB)ᵀ) * Xᵀ +
      QBᵀ * QB).PosDef) :
    logConstrainedGaussian (A + σᵀ * σ) QR + Real.log |(σ * (X * CR)).det| =
      ((Fintype.card e : ℝ) - Fintype.card f) / 2 * Real.log (2 * Real.pi) -
        Real.log (A + X * (Xᵀ * X * CB * ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB))⁻¹ * (Xᵀ * X * CB)ᵀ) *
          Xᵀ + QBᵀ * QB).det / 2 +
        Real.log (1 + marginalPrecision (A + X * (Xᵀ * X * CB *
          ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB))⁻¹ * (Xᵀ * X * CB)ᵀ) * Xᵀ) QB).det / 2 +
        Real.log (Xᵀ * X + a • (Tᵀ * T)).det +
        Real.log (T * ((Xᵀ * X + a • (Tᵀ * T))⁻¹ * (Xᵀ * X + a • (Tᵀ * T))⁻¹) * Tᵀ).det / 2 ∧
      (A + σᵀ * σ + QRᵀ * QR).PosDef := by
  obtain ⟨hV, hΦ, hQV, hVX, hρΦ⟩ := det_one_sub_mul_mul_eq_one_and hQX hΛX hQB hρE hTE
  have hT : IsUnit (T * Tᵀ).det := isUnit_det_mul_transpose_of_surjective fun v ↦
    ⟨E *ᵥ v, by rw [mulVecLin_apply, mulVec_mulVec, hTE, one_mulVec]⟩
  have hTCB : T * CB = 0 := by rw [← hρΦ, Matrix.mul_assoc, hΦC, hρC]
  have hCB : (CBᵀ * CB).det = (T * Tᵀ).det :=
    det_transpose_mul_self_eq_of_mul_eq eg hρΦ hΦC hρC hCR hρ hΦ hT
  have hPpd : (Xᵀ * X + a • (Tᵀ * T)).PosDef :=
    posDef_transpose_mul_add_smul_transpose_mul (D := X) (T := T)
      (fun χ hXχ hTχ ↦ eq_zero_of_mulVec_eq_zero_of_shear eg hΛX hρE hTE hρC hCR hρ hσ hXχ hTχ) ha
  have hPu : IsUnit (Xᵀ * X + a • (Tᵀ * T)).det := hPpd.det_pos.ne'.isUnit
  have hΔ : (Xᵀ * X)ᵀ = Xᵀ * X := by rw [transpose_mul, transpose_transpose]
  have hgh := log_det_transpose_mul_mul_self_mul_eq eg hTCB hT hCB hΔ hPu
  have hGK : (Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB) = CBᵀ * (Xᵀ * X * (Xᵀ * X)) * CB := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hKK : IsUnit ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB)).det :=
    isUnit_det_landauGram_of_shear eg hΛX hρE hTE hρC hCR hρ hΦC hσ
  obtain ⟨σL, hσL⟩ := exists_transpose_mul_self_eq_mul_mul_inv X (Xᵀ * X * CB)
  have hdetL := det_mul_mul_sq_eq_of_transpose_mul_self_eq hKK hσL
  have hσLu : IsUnit (σL * (X * CB)).det := by
    refine isUnit_iff_ne_zero.2 fun h0 ↦ hKK.ne_zero ?_
    rw [← hdetL, h0]
    ring
  have hQBX : QB * X = Xc * T := by
    rw [hQB, Matrix.sub_mul, hQX, Matrix.mul_assoc, hΛX, Matrix.mul_sub, sub_sub_cancel]
  have hQD : QB * (X * CB) = 0 := by
    rw [← Matrix.mul_assoc, hQBX, Matrix.mul_assoc, hTCB, Matrix.mul_zero]
  have hAD : A * (X * CB) = 0 := by rw [← Matrix.mul_assoc, hAX, Matrix.zero_mul]
  have hσV : σ * (1 - X * E * Λ) * (X * CB) = σ * (X * CR) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - X * E * Λ), hVX, Matrix.mul_assoc, hΦC]
  have hσVu : IsUnit (σ * (1 - X * E * Λ) * (X * CB)).det := by
    rw [hσV]
    exact hσ
  have hVu : IsUnit (1 - X * E * Λ).det := by
    rw [hV]
    exact isUnit_one
  have hQBW : QB * ((1 - X * E * Λ)⁻¹ * (QRᵀ * (QR * QRᵀ)⁻¹)) = 1 := by
    rw [← hQV, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hVu, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hQ]
  have hQBu : IsUnit (QB * QBᵀ).det := isUnit_det_mul_transpose_of_surjective fun v ↦
    ⟨((1 - X * E * Λ)⁻¹ * (QRᵀ * (QR * QRᵀ)⁻¹)) *ᵥ v, by
      rw [mulVecLin_apply, mulVec_mulVec, hQBW, one_mulVec]⟩
  have hLσ : (A + σLᵀ * σL + QBᵀ * QB).PosDef := by
    rw [hσL]
    exact hL
  have hLσ1 : (A + σLᵀ * σL + QBᵀ * (1 : Matrix f f ℝ) * QB).PosDef := by
    rw [Matrix.mul_one]
    exact hLσ
  have hC₁ : IsUnit (compression (kernelProj QB) (A + σLᵀ * σL)).det := by
    have h := isUnit_det_compression_of_posDef hLσ1 hQBu
    rwa [compression_kernelProj_add hQBu] at h
  have hFP := logConstrainedGaussian_add_log_abs_det_eq hQBu hA hAD hQD hσLu hσVu hC₁
  have hPV : (A + (σ * (1 - X * E * Λ))ᵀ * (σ * (1 - X * E * Λ)) + QBᵀ * QB).PosDef :=
    (posDef_add_transpose_mul_self_add_iff hA hAD hQD hσVu).2
      ((posDef_add_transpose_mul_self_add_iff hA hAD hQD hσLu).1 hLσ)
  have hsh := logConstrainedGaussian_shear_of_target hA hAX hQX hΛX hQB hρE hTE hQBu
    hPV.det_pos.ne'.isUnit hFP.2
  have hReg := logConstrainedGaussian_eq_sub_log_det_add_of_posDef (1 : Matrix f f ℝ) hLσ1 hQBu
  have hlogL : Real.log |(σL * (X * CB)).det| =
      Real.log ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB)).det / 2 := by
    rw [← hdetL, Real.log_pow, Real.log_abs]
    push_cast
    ring
  refine ⟨?_, posDef_add_transpose_mul_self_add_of_shear hA hAX hQX hΛX hQB hρE hTE hPV⟩
  rw [← hsh, ← hσV, ← hFP.1, hReg, hσL, Matrix.mul_one, hlogL, hGK, hgh.2]
  ring

/-- **Joint witness of the hypotheses of `Matrix.logConstrainedGaussian_add_log_abs_det_eq_landau`**
with a basis change `Φ = 1 - E (ρ - T) ≠ 1`: on the two-site cycle (`X` its gauge derivative,
`A = Q_Rᵀ Q_R` the square of the holonomy), with the centre restriction `ρ = (1, 0)`, the weighted
average `T = (1/3, 2/3)`, the potential `Λ = (0, 2/3)`, `E = (1, 1)ᵀ`, `C_R = (0, 1)ᵀ`,
`C_B = (-2/3, 1/3)ᵀ` (`C_B ≠ C_R`, `T ≠ ρ`), every hypothesis holds; the Landau form is `4 • 1`.
The shear itself is trivial here: `X E = 0` and `X_c = 0`, so `V = 1 - X E Λ = 1` and
`Q_B = Q_R`. -/
theorem exists_landau_premises_joint : ∃ (X : Matrix (Fin 2) (Fin 2) ℝ)
    (Xc : Matrix (Fin 1) (Fin 1) ℝ) (QR ρ T Λ : Matrix (Fin 1) (Fin 2) ℝ)
    (E CR CB : Matrix (Fin 2) (Fin 1) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (σ : Matrix (Fin 1) (Fin 2) ℝ),
    Aᵀ = A ∧ A * X = 0 ∧ QR * X = Xc * ρ ∧ Λ * X = ρ - T ∧ ρ * E = 1 ∧ T * E = 1 ∧
      ρ * CR = 0 ∧ CRᵀ * CR = 1 ∧ ρ * ρᵀ = 1 ∧ (1 - E * (ρ - T)) * CB = CR ∧
      IsUnit (QR * QRᵀ).det ∧ IsUnit (σ * (X * CR)).det ∧
      (A + X * (Xᵀ * X * CB * ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB))⁻¹ * (Xᵀ * X * CB)ᵀ) * Xᵀ +
        (QR - Xc * Λ)ᵀ * (QR - Xc * Λ)).PosDef ∧ CB ≠ CR ∧ T ≠ ρ := by
  refine ⟨!![-1, 1; 1, -1], 0, !![1, 1], !![1, 0], !![1 / 3, 2 / 3], !![0, 2 / 3], !![1; 1],
    !![0; 1], !![-2 / 3; 1 / 3], !![1, 1; 1, 1], !![1, 0], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.zero_mul]
    ext i j
    fin_cases i
    fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i
    fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · refine isUnit_iff_ne_zero.2 ?_
    rw [Matrix.det_fin_one]
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · refine isUnit_iff_ne_zero.2 ?_
    rw [Matrix.det_fin_one]
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · have hK : (!![-1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![-1, 1; 1, -1] *
        (!![-2 / 3; 1 / 3] : Matrix (Fin 2) (Fin 1) ℝ) =
        (!![-2; 2] : Matrix (Fin 2) (Fin 1) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    have hKK : ((!![-2; 2] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *
        (!![-2; 2] : Matrix (Fin 2) (Fin 1) ℝ))⁻¹ =
        (!![1 / 8] : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_left_inv ?_
      ext i j
      fin_cases i
      fin_cases j
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    have h4 : ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := PosDef.one.smul (by norm_num)
    rw [hK, hKK]
    convert h4 using 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  · intro h
    have h1 := congrFun (congrFun h 0) 0
    norm_num at h1
  · intro h
    have h1 := congrFun (congrFun h 0) 0
    norm_num at h1

/-- **The Landau projection is determined by its range**: let `S` be the kernel of the gauge
constraint, spanned by the columns of `C` (`S (C w)`, and every `μ ∈ S` is some `C w`), and
`K = Δ C` with `Kᵀ K` invertible. A matrix `R` fixing `Δ μ` for `μ ∈ S` and killing every `v`
orthogonal to all `Δ μ`, `μ ∈ S`, is `K (Kᵀ K)⁻¹ Kᵀ`: write `v = P v + (v - P v)` with
`P v ∈ Δ S` and `Kᵀ (v - P v) = 0`. In particular the Landau projection does not depend on the
basis `C` of `S`. -/
theorem eq_landauProjection_of_forall_fix {l g : Type*} [Fintype l] [Fintype g] [DecidableEq g]
    {Δ R : Matrix l l ℝ} {C : Matrix l g ℝ} {S : (l → ℝ) → Prop}
    (hSC : ∀ w, S (C *ᵥ w)) (hCS : ∀ μ, S μ → ∃ w, C *ᵥ w = μ)
    (hK : IsUnit ((Δ * C)ᵀ * (Δ * C)).det)
    (hfix : ∀ μ, S μ → R *ᵥ (Δ *ᵥ μ) = Δ *ᵥ μ)
    (hkill : ∀ v, (∀ μ, S μ → v ⬝ᵥ (Δ *ᵥ μ) = 0) → R *ᵥ v = 0) :
    R = Δ * C * ((Δ * C)ᵀ * (Δ * C))⁻¹ * (Δ * C)ᵀ := by
  set P := Δ * C * ((Δ * C)ᵀ * (Δ * C))⁻¹ * (Δ * C)ᵀ with hP
  have hKP : (Δ * C)ᵀ * P = (Δ * C)ᵀ := by
    calc (Δ * C)ᵀ * P
        = (Δ * C)ᵀ * (Δ * C) * ((Δ * C)ᵀ * (Δ * C))⁻¹ * (Δ * C)ᵀ := by
          simp only [hP, Matrix.mul_assoc]
      _ = (Δ * C)ᵀ := by rw [mul_nonsing_inv _ hK, Matrix.one_mul]
  refine Matrix.ext_iff_mulVec.2 fun v ↦ ?_
  have h1 : R *ᵥ (P *ᵥ v) = P *ᵥ v := by
    have e : P *ᵥ v = Δ *ᵥ (C *ᵥ (((Δ * C)ᵀ * (Δ * C))⁻¹ *ᵥ ((Δ * C)ᵀ *ᵥ v))) := by
      simp only [hP, mulVec_mulVec, Matrix.mul_assoc]
    rw [e]
    exact hfix _ (hSC _)
  have h2 : R *ᵥ (v - P *ᵥ v) = 0 := by
    refine hkill _ fun μ hμ ↦ ?_
    obtain ⟨w, rfl⟩ := hCS μ hμ
    rw [mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_sub, mulVec_mulVec, hKP,
      sub_self, zero_dotProduct]
  calc R *ᵥ v = R *ᵥ (P *ᵥ v + (v - P *ᵥ v)) := by rw [add_sub_cancel]
    _ = P *ᵥ v := by rw [mulVec_add, h1, h2, add_zero]

/-- **The Landau projection does not depend on the basis**: if the columns of `C` and of `C'`
both span the subspace `S` (`S (C w)`, every `μ ∈ S` is some `C w`, and the same for `C'`) and
`Kᵀ K`, `K'ᵀ K'` are invertible, `K = Δ C`, `K' = Δ C'`, then
`K' (K'ᵀ K')⁻¹ K'ᵀ = K (Kᵀ K)⁻¹ Kᵀ`: the left side fixes `Δ μ`, `μ ∈ S`, and kills the vectors
orthogonal to them (`Matrix.eq_landauProjection_of_forall_fix`). -/
theorem landauProjection_eq_of_forall_span {l g g' : Type*} [Fintype l] [Fintype g]
    [Fintype g'] [DecidableEq g] [DecidableEq g'] {Δ : Matrix l l ℝ} {C : Matrix l g ℝ}
    {C' : Matrix l g' ℝ} {S : (l → ℝ) → Prop} (hSC : ∀ w, S (C *ᵥ w))
    (hCS : ∀ μ, S μ → ∃ w, C *ᵥ w = μ) (hSC' : ∀ w, S (C' *ᵥ w))
    (hCS' : ∀ μ, S μ → ∃ w, C' *ᵥ w = μ) (hK : IsUnit ((Δ * C)ᵀ * (Δ * C)).det)
    (hK' : IsUnit ((Δ * C')ᵀ * (Δ * C')).det) :
    Δ * C' * ((Δ * C')ᵀ * (Δ * C'))⁻¹ * (Δ * C')ᵀ =
      Δ * C * ((Δ * C)ᵀ * (Δ * C))⁻¹ * (Δ * C)ᵀ := by
  have hPK : Δ * C' * ((Δ * C')ᵀ * (Δ * C'))⁻¹ * (Δ * C')ᵀ * (Δ * C') = Δ * C' := by
    rw [Matrix.mul_assoc (Δ * C' * _), Matrix.mul_assoc (Δ * C'), nonsing_inv_mul _ hK',
      Matrix.mul_one]
  refine eq_landauProjection_of_forall_fix hSC hCS hK (fun μ hμ ↦ ?_) (fun v hv ↦ ?_)
  · obtain ⟨w, rfl⟩ := hCS' μ hμ
    simp only [mulVec_mulVec]
    rw [hPK]
  · have hKv : (Δ * C')ᵀ *ᵥ v = 0 := by
      funext j
      have h := hv _ (hSC' (Pi.single j 1))
      rw [mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct_single, mul_one] at h
      exact h
    rw [← mulVec_mulVec, hKv, mulVec_zero]

/-- **Positivity of the Landau form from a gauge-fixed coercivity**: if
`γ ‖x‖² ≤ K' (xᵀ A x + ‖R Xᵀ x‖² + ‖Q_B x‖²)` with `γ, K' > 0` for a matrix `R` fixing
`Xᵀ X μ` and killing the vectors orthogonal to them (`μ` in the kernel `S` of the gauge
constraint, spanned by `C`), and `Kᵀ K` is invertible for `K = Xᵀ X C`, then
`A + X R_L Xᵀ + Q_Bᵀ Q_B` is positive definite, `R_L = K (Kᵀ K)⁻¹ Kᵀ`: `R = R_L`
(`Matrix.eq_landauProjection_of_forall_fix`), a star projection
(`Matrix.isStarProjection_mul_inv_mul_conjTranspose`), so `‖R v‖² = vᵀ R v`. -/
theorem posDef_landau_of_forall_le {e l f g : Type*} [Fintype e] [Fintype l] [Fintype f]
    [Fintype g] [DecidableEq g] {A : Matrix e e ℝ} {X : Matrix e l ℝ}
    {QB : Matrix f e ℝ} {C : Matrix l g ℝ} {R : Matrix l l ℝ} {S : (l → ℝ) → Prop} {γ K' : ℝ}
    (hA : Aᵀ = A) (hγ : 0 < γ) (hK' : 0 < K') (hSC : ∀ w, S (C *ᵥ w))
    (hCS : ∀ μ, S μ → ∃ w, C *ᵥ w = μ) (hK : IsUnit ((Xᵀ * X * C)ᵀ * (Xᵀ * X * C)).det)
    (hfix : ∀ μ, S μ → R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ))
    (hkill : ∀ v, (∀ μ, S μ → v ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = 0) → R *ᵥ v = 0)
    (hcoer : ∀ x, ∑ i, γ * x i ^ 2 ≤
      K' * (x ⬝ᵥ (A *ᵥ x) + ∑ j, (R *ᵥ (Xᵀ *ᵥ x)) j ^ 2 + (QB *ᵥ x) ⬝ᵥ (QB *ᵥ x))) :
    (A + X * (Xᵀ * X * C * ((Xᵀ * X * C)ᵀ * (Xᵀ * X * C))⁻¹ * (Xᵀ * X * C)ᵀ) * Xᵀ +
      QBᵀ * QB).PosDef := by
  have hRP : R = Xᵀ * X * C * ((Xᵀ * X * C)ᵀ * (Xᵀ * X * C))⁻¹ * (Xᵀ * X * C)ᵀ :=
    eq_landauProjection_of_forall_fix (Δ := Xᵀ * X) hSC hCS hK
      (fun μ hμ ↦ by simpa only [mulVec_mulVec] using hfix μ hμ)
      (fun v hv ↦ hkill v fun μ hμ ↦ by rw [mulVec_mulVec]; exact hv μ hμ)
  have hSP := isStarProjection_mul_inv_mul_conjTranspose (X := Xᵀ * X * C)
    ((isUnit_iff_isUnit_det _).2 (by simpa only [conjTranspose_eq_transpose_of_trivial] using hK))
  rw [conjTranspose_eq_transpose_of_trivial, ← hRP] at hSP
  have hRT : Rᵀ = R := by
    have h := hSP.isSelfAdjoint
    rwa [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hRR : R * R = R := hSP.isIdempotentElem
  rw [← hRP]
  have hsq : ∀ v : l → ℝ, ∑ j, (R *ᵥ v) j ^ 2 = v ⬝ᵥ (R *ᵥ v) := by
    intro v
    have h : ∑ j, (R *ᵥ v) j ^ 2 = (R *ᵥ v) ⬝ᵥ (R *ᵥ v) := by simp only [dotProduct, sq]
    rw [h, dotProduct_mulVec, ← mulVec_transpose, hRT, mulVec_mulVec, hRR, dotProduct_comm]
  have hq : ∀ x : e → ℝ, x ⬝ᵥ ((A + X * R * Xᵀ + QBᵀ * QB) *ᵥ x) =
      x ⬝ᵥ (A *ᵥ x) + ∑ j, (R *ᵥ (Xᵀ *ᵥ x)) j ^ 2 + (QB *ᵥ x) ⬝ᵥ (QB *ᵥ x) := by
    intro x
    have h2 : x ⬝ᵥ ((X * R * Xᵀ) *ᵥ x) = (Xᵀ *ᵥ x) ⬝ᵥ (R *ᵥ (Xᵀ *ᵥ x)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x X, ← mulVec_transpose]
    have h3 : x ⬝ᵥ ((QBᵀ * QB) *ᵥ x) = (QB *ᵥ x) ⬝ᵥ (QB *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_mulVec x QBᵀ, ← mulVec_transpose, transpose_transpose]
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, h2, h3, hsq]
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_mul,
      transpose_transpose, hA, hRT, Matrix.mul_assoc]
  · intro x hx
    rw [star_trivial, hq x]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have hi' : x i ≠ 0 := hi
    have hpos : 0 < ∑ j, γ * x j ^ 2 :=
      Finset.sum_pos' (fun j _ ↦ mul_nonneg hγ.le (sq_nonneg _))
        ⟨i, Finset.mem_univ _, mul_pos hγ (lt_of_le_of_ne (sq_nonneg _)
          (Ne.symm (pow_ne_zero 2 hi')))⟩
    exact pos_of_mul_pos_right (hpos.trans_le (hcoer x)) hK'.le

section Tower

universe u v

/-- **The tower form of the realised identity** (for `∑_{j<k} log Z^{(j)}`): for a tower
with surjective steps whose composed slice has `|det (σ_tot X C_R)| = 1` and whose composed
constraint `Q_k` carries the shear data of `Matrix.logConstrainedGaussian_add_log_abs_det_eq_landau`
(`Q_R = Q_k`, gauge directions `X C_R`), for `a > 0` and the Landau form `A + X R Xᵀ + Q_Bᵀ Q_B`
positive definite,
`∑_{j<k} log Z^{(j)} = (n_0 - n_k)/2 log 2π - ½ log det (A + X R Xᵀ + Q_Bᵀ Q_B)
  + ½ log det (1 + M(A + X R Xᵀ, Q_B)) + log det P_s + ½ log det K_s`.
The stage hypotheses follow from the root positivity of that identity
(`Matrix.towerLogNormaliser_eq_regulated_of_posDef`). -/
theorem towerLogNormaliser_eq_landau {Y : ℕ → Type u} [∀ j, Fintype (Y j)]
    [∀ j, DecidableEq (Y j)] {G : ℕ → Type v} [∀ j, Fintype (G j)] [∀ j, DecidableEq (G j)]
    {l c : Type*} [Fintype l] [Fintype c] [DecidableEq l] [DecidableEq c]
    (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ) {A : Matrix (Y 0) (Y 0) ℝ} (hA : Aᵀ = A)
    (σ₀ : Matrix (G 0) (Y 0) ℝ) (σ : ∀ j, Matrix (G (j + 1)) (Y (j + 1)) ℝ) (k : ℕ)
    (hq : ∀ j < k, IsUnit (q j * (q j)ᵀ).det) (eg : (G 0 ⊕ (Σ j : Fin k, G (j + 1))) ⊕ c ≃ l)
    {X : Matrix (Y 0) l ℝ} {Xc : Matrix (Y k) c ℝ} {QB : Matrix (Y k) (Y 0) ℝ}
    {ρ T : Matrix c l ℝ} {Λ : Matrix c (Y 0) ℝ} {E : Matrix l c ℝ}
    {CR CB : Matrix l (G 0 ⊕ (Σ j : Fin k, G (j + 1))) ℝ} {a : ℝ} (ha : 0 < a)
    (hAX : A * X = 0) (hQX : towerConstraint q k * X = Xc * ρ) (hΛX : Λ * X = ρ - T)
    (hQB : QB = towerConstraint q k - Xc * Λ) (hρE : ρ * E = 1) (hTE : T * E = 1)
    (hρC : ρ * CR = 0) (hCR : CRᵀ * CR = 1) (hρ : ρ * ρᵀ = 1)
    (hΦC : (1 - E * (ρ - T)) * CB = CR) (hσD : |(towerSlice q σ₀ σ k * (X * CR)).det| = 1)
    (hL : (A + X * (Xᵀ * X * CB * ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB))⁻¹ * (Xᵀ * X * CB)ᵀ) * Xᵀ +
      QBᵀ * QB).PosDef) :
    towerLogNormaliser q (fun j ↦ (σ j)ᵀ * σ j) (A + σ₀ᵀ * σ₀) k =
      ((Fintype.card (Y 0) : ℝ) - Fintype.card (Y k)) / 2 * Real.log (2 * Real.pi) -
        Real.log (A + X * (Xᵀ * X * CB * ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB))⁻¹ * (Xᵀ * X * CB)ᵀ) *
          Xᵀ + QBᵀ * QB).det / 2 +
        Real.log (1 + marginalPrecision (A + X * (Xᵀ * X * CB *
          ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB))⁻¹ * (Xᵀ * X * CB)ᵀ) * Xᵀ) QB).det / 2 +
        Real.log (Xᵀ * X + a • (Tᵀ * T)).det +
        Real.log (T * ((Xᵀ * X + a • (Tᵀ * T))⁻¹ * (Xᵀ * X + a • (Tᵀ * T))⁻¹) * Tᵀ).det / 2 := by
  have hσDu : IsUnit (towerSlice q σ₀ σ k * (X * CR)).det :=
    isUnit_iff_ne_zero.2 fun h0 ↦ by rw [h0, abs_zero] at hσD; exact zero_ne_one hσD
  have hQk := isUnit_det_towerConstraint q k hq
  have hC := logConstrainedGaussian_add_log_abs_det_eq_landau eg ha hA hAX hQX hΛX hQB hρE hTE
    hρC hCR hρ hΦC hQk hσDu hL
  have hAD : A * (X * CR) = 0 := by rw [← Matrix.mul_assoc, hAX, Matrix.zero_mul]
  have hQD : towerConstraint q k * (X * CR) = 0 := by
    rw [← Matrix.mul_assoc, hQX, Matrix.mul_assoc, hρC, Matrix.mul_zero]
  have hPD1 : (A + (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k +
      (towerConstraint q k)ᵀ * (1 : Matrix (Y k) (Y k) ℝ) * towerConstraint q k).PosDef := by
    rw [Matrix.mul_one]
    exact hC.2
  rw [towerLogNormaliser_eq_regulated_of_posDef q hA σ₀ σ k hq hAD hQD hσD 1 hPD1,
    ← logConstrainedGaussian_eq_sub_log_det_add_of_posDef 1 hPD1 hQk, ← hC.1, hσD, Real.log_one,
    add_zero]

end Tower

end Matrix

/-! ### Axiom guards -/

/-- info: 'Matrix.exists_transpose_mul_self_eq_mul_mul_inv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_transpose_mul_self_eq_mul_mul_inv

/-- info: 'Matrix.logConstrainedGaussian_add_log_abs_det_eq_landau' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.logConstrainedGaussian_add_log_abs_det_eq_landau

/-- info: 'Matrix.exists_landau_premises_joint' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_landau_premises_joint

/-- info: 'Matrix.towerLogNormaliser_eq_landau' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.towerLogNormaliser_eq_landau

/-- info: 'Matrix.isUnit_det_landauGram_of_shear' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isUnit_det_landauGram_of_shear

/-- info: 'Matrix.eq_landauProjection_of_forall_fix' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.eq_landauProjection_of_forall_fix

/-- info: 'Matrix.posDef_landau_of_forall_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.posDef_landau_of_forall_le

/-- info:
'Matrix.landauProjection_eq_of_forall_span' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.landauProjection_eq_of_forall_span
