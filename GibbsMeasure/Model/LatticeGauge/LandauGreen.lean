/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LandauTrick

/-!
# The Landau projection through the Green function of the gauge fixing

For a gradient `G : ℝ^σ → ℝ^β` and an average `Q' : ℝ^σ → ℝ^ζ` of the potentials, with
`Δ = Gᵀ G`, the Green function of the gauge fixing is `G' = (Δ + Q'ᵀ Q')⁻¹` and its mass is
`M' = (Q' G'² Q'ᵀ)⁻¹`. Then

  `Matrix.landauProjectionOf G Q' = 1 - G' Q'ᵀ M' Q' G'`

(`Matrix.landauProjectionOf_eq_one_sub`): the orthogonal projection onto `Δ (ker Q')` of the
averaged complex (T. Bałaban, CMP 99 (1985), 389, (3.21)) is the projection `R` of
(3.25), the form in which Bałaban's infrared term `W_B = Q† Q - ∂ (1 - R) ∂†` is built
([CA] (representation-covariance-1); `MagneticSymbol.averagingRegulator` for its truncated jets).
Both are symmetric idempotents with range `Δ (ker Q')`: `Q' G' R = 0` and `Δ G' R = R` put the
range of `R` in `Δ (ker Q')`, and `G' Δ χ = χ` on `ker Q'` gives `R Δ χ = Δ χ`.

## References

* [CA] *Theorem 0: complete account*, §10.6, Lemma (representation-covariance).
-/

@[expose] public section

open Function

namespace Matrix

variable {σ β ζ : Type*} [Fintype σ] [Fintype β] [Fintype ζ] [DecidableEq σ] [DecidableEq ζ]

omit [Fintype β] [DecidableEq σ] in
theorem ext_of_forall_mulVec {M N : Matrix σ σ ℝ} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  classical
  ext i j
  simpa using congrFun (h (Pi.single j 1)) i

/-- **The Landau projection is `1 - G' Q'ᵀ M' Q' G'`**, `G' = (Gᵀ G + Q'ᵀ Q')⁻¹`,
`M' = (Q' G' G' Q'ᵀ)⁻¹` (T. Bałaban, CMP 99 (1985), 389, (3.21) and (3.25)), when a potential in
`ker Q'` with zero gradient vanishes and both inverted matrices are invertible. -/
theorem landauProjectionOf_eq_one_sub (G : Matrix β σ ℝ) (Q' : Matrix ζ σ ℝ)
    (hG : ∀ χ, G *ᵥ χ = 0 → Q' *ᵥ χ = 0 → χ = 0)
    (hA : IsUnit (Gᵀ * G + Q'ᵀ * Q').det)
    (hB : IsUnit (Q' * (Gᵀ * G + Q'ᵀ * Q')⁻¹ * (Gᵀ * G + Q'ᵀ * Q')⁻¹ * Q'ᵀ).det) :
    landauProjectionOf G Q' =
      1 - (Gᵀ * G + Q'ᵀ * Q')⁻¹ * Q'ᵀ *
        (Q' * (Gᵀ * G + Q'ᵀ * Q')⁻¹ * (Gᵀ * G + Q'ᵀ * Q')⁻¹ * Q'ᵀ)⁻¹ * Q' *
          (Gᵀ * G + Q'ᵀ * Q')⁻¹ := by
  set Δ := Gᵀ * G with hΔ
  set A := Δ + Q'ᵀ * Q' with hA_def
  set G' := A⁻¹ with hG'_def
  set B := Q' * G' * G' * Q'ᵀ with hB_def
  set M' := B⁻¹ with hM'_def
  set R := 1 - G' * Q'ᵀ * M' * Q' * G' with hR_def
  set E := kerBasis Q'
  set K := Δ * E with hK_def
  -- symmetry
  have hΔt : Δᵀ = Δ := by rw [hΔ, transpose_mul, transpose_transpose]
  have hAt : Aᵀ = A := by
    rw [hA_def, transpose_add, hΔt, transpose_mul, transpose_transpose]
  have hG't : G'ᵀ = G' := by rw [hG'_def, transpose_nonsing_inv, hAt]
  have hBt : Bᵀ = B := by
    simp only [hB_def, transpose_mul, transpose_transpose, hG't, Matrix.mul_assoc]
  have hM't : M'ᵀ = M' := by rw [hM'_def, transpose_nonsing_inv, hBt]
  have hRt : Rᵀ = R := by
    simp only [hR_def, transpose_sub, transpose_one, transpose_mul, transpose_transpose, hG't,
      hM't, Matrix.mul_assoc]
  -- the inverses
  have hAG' : A * G' = 1 := mul_nonsing_inv A hA
  have hG'A : G' * A = 1 := nonsing_inv_mul A hA
  have hBM' : B * M' = 1 := mul_nonsing_inv B hB
  -- `Q' G' R = 0` and `Δ G' R = R`
  have h1 : Q' * G' * R = 0 := by
    have : Q' * G' * (G' * Q'ᵀ * M' * Q' * G') = B * M' * (Q' * G') := by
      simp only [hB_def, Matrix.mul_assoc]
    rw [hR_def, Matrix.mul_sub, Matrix.mul_one, this, hBM', Matrix.one_mul, sub_self]
  have hΔG' : Δ * G' = 1 - Q'ᵀ * Q' * G' := by
    rw [eq_sub_iff_add_eq, ← Matrix.add_mul, ← hA_def, hAG']
  have h2 : Δ * G' * R = R := by
    rw [hΔG', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (Q'ᵀ * Q'), Matrix.mul_assoc Q'ᵀ,
      ← Matrix.mul_assoc Q' G' R, h1, Matrix.mul_zero, sub_zero]
  -- `R K = K`
  have hQE : Q' * E = 0 := by
    ext i c
    have := congrFun (mulVec_kerBasis_mulVec Q' (Pi.single c 1)) i
    rw [mulVec_mulVec] at this
    simpa [mulVec_single] using this
  have hG'Δ : G' * Δ = 1 - G' * Q'ᵀ * Q' := by
    rw [eq_sub_iff_add_eq, Matrix.mul_assoc G' Q'ᵀ Q', ← Matrix.mul_add, ← hA_def, hG'A]
  have h3 : R * K = K := by
    have hG'K : G' * K = E := by
      rw [hK_def, ← Matrix.mul_assoc, hG'Δ, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_assoc (G' * Q'ᵀ), hQE, Matrix.mul_zero, sub_zero]
    rw [hR_def, Matrix.sub_mul, Matrix.one_mul]
    have : G' * Q'ᵀ * M' * Q' * G' * K = G' * Q'ᵀ * M' * (Q' * E) := by
      rw [Matrix.mul_assoc _ G' K, hG'K]
      simp only [Matrix.mul_assoc]
    rw [this, hQE, Matrix.mul_zero, sub_zero]
  -- the projection `P = K (Kᵀ K)⁻¹ Kᵀ`
  have hKi : Injective K.mulVec := injective_mulVec_transpose_mul_mul_kerBasis hG
  have hKK : (Kᵀ * K).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      PosDef.conjTranspose_mul_self K hKi
  have hKKu : IsUnit (Kᵀ * K).det := hKK.det_pos.ne'.isUnit
  set P := landauProjectionOf G Q' with hP_def
  have hPdef : P = K * (Kᵀ * K)⁻¹ * Kᵀ := rfl
  clear_value P K
  have hX : ((Kᵀ * K)⁻¹)ᵀ = (Kᵀ * K)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  have hPt : Pᵀ = P := by
    rw [hPdef, transpose_mul, transpose_mul, transpose_transpose, hX, Matrix.mul_assoc]
  have hPK : P * K = K := by
    rw [hPdef, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hKKu, Matrix.mul_one]
  -- `R P = P` and `P R = R`
  have hRP : R * P = P := by
    rw [hPdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h3]
  have hPR : P * R = R := by
    refine ext_of_forall_mulVec fun v ↦ ?_
    have hq : Q' *ᵥ (G' *ᵥ (R *ᵥ v)) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, h1, zero_mulVec]
    obtain ⟨c, hc⟩ := exists_kerBasis_mulVec_eq Q' hq
    have hRv : R *ᵥ v = K *ᵥ c := by
      rw [hK_def, ← mulVec_mulVec, hc, mulVec_mulVec, mulVec_mulVec, h2]
    rw [← mulVec_mulVec, hRv, mulVec_mulVec, hPK]
  calc P = R * P := hRP.symm
    _ = (P * R)ᵀ := by rw [transpose_mul, hPt, hRt]
    _ = R := by rw [hPR, hRt]

end Matrix
