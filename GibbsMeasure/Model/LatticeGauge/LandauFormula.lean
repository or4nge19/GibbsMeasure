/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LandauTrick
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GramProjection

/-!
# The Landau projection is Bałaban's formula (3.25)

The Landau projection of an averaged complex, `Matrix.landauProjectionOf G Q′ = K (Kᵀ K)⁻¹ Kᵀ`
with `K = Gᵀ G E` (`E` a basis matrix of `ker Q′`), is the orthogonal projection onto
`Δ (ker Q′)`, `Δ = Gᵀ G`. T. Bałaban, CMP 99 (1985), 389, (3.25), writes the same projection as

  `R = I - G′ Q′ᵀ (Q′ G′² Q′ᵀ)⁻¹ Q′ G′`, `G′ = (Δ + a Q′ᵀ Q′)⁻¹`.

**Theorem** (`Matrix.landauProjectionOf_eq_one_sub`). If a potential with zero gradient in
`ker Q′` vanishes, `Q′` has independent rows and `a > 0`, the two are equal. So there is one
Landau projection: W94's `landauProjectionOf` with `Q′` the block mean is Bałaban's `R(1)`.
Proof: both are star projections (`Matrix.isStarProjection_mul_inv_mul_conjTranspose`); `R`
fixes the columns of `K`, since `Q′ G′ Gᵀ G E = Q′ E - a Q′ G′ Q′ᵀ Q′ E = 0`; and every vector
fixed by `R` is `Δ λ` with `Q′ λ = 0`, i.e. a column combination of `K`, which `K (Kᵀ K)⁻¹ Kᵀ`
fixes (`Matrix.eq_of_isStarProjection_of_mul_eq`).
-/

@[expose] public section

open Matrix Function

namespace Matrix

variable {σ β ζ : Type*} [Fintype σ] [Fintype β] [Fintype ζ] [DecidableEq σ] [DecidableEq ζ]

/-- **The Landau projection is Bałaban's formula** (T. Bałaban, CMP 99 (1985), 389, (3.25)):
if a potential in `ker Q′` with zero gradient vanishes, `Q′` has independent rows and `a > 0`,
then with `G′ = (Gᵀ G + a Q′ᵀ Q′)⁻¹`,
`landauProjectionOf G Q′ = 1 - G′ Q′ᵀ (Q′ G′ G′ Q′ᵀ)⁻¹ Q′ G′`. -/
theorem landauProjectionOf_eq_one_sub (G : Matrix β σ ℝ) (Q' : Matrix ζ σ ℝ)
    (hGQ : ∀ χ, G *ᵥ χ = 0 → Q' *ᵥ χ = 0 → χ = 0) (hQ : Injective Q'.vecMul) {a : ℝ}
    (ha : 0 < a) :
    landauProjectionOf G Q' =
      1 - (Gᵀ * G + a • (Q'ᵀ * Q'))⁻¹ * Q'ᵀ *
        (Q' * (Gᵀ * G + a • (Q'ᵀ * Q'))⁻¹ * (Gᵀ * G + a • (Q'ᵀ * Q'))⁻¹ * Q'ᵀ)⁻¹ *
        (Q' * (Gᵀ * G + a • (Q'ᵀ * Q'))⁻¹) := by
  set B := Gᵀ * G + a • (Q'ᵀ * Q') with hBdef
  have hBpd : B.PosDef := posDef_transpose_mul_add_smul_transpose_mul hGQ ha
  have hBd : IsUnit B.det := hBpd.det_pos.ne'.isUnit
  have hBs : B⁻¹ᵀ = B⁻¹ := by
    have h := hBpd.isHermitian.inv
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  -- the Gram projection of `X = B⁻¹ Q′ᵀ`
  set X := B⁻¹ * Q'ᵀ with hXdef
  have hXH : Xᴴ = Q' * B⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial, hXdef, transpose_mul, transpose_transpose, hBs]
  have hXinj : Injective X.mulVec := fun v w h ↦ by
    have h' : B⁻¹ *ᵥ (Q'ᵀ *ᵥ v) = B⁻¹ *ᵥ (Q'ᵀ *ᵥ w) := by
      simpa only [hXdef, mulVec_mulVec] using h
    have hB' : Injective (B⁻¹).mulVec :=
      mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_nonsing_inv_det _ hBd))
    have h'' := hB' h'
    rw [mulVec_transpose, mulVec_transpose] at h''
    exact hQ h''
  have hXX : IsUnit (Xᴴ * X) :=
    (isUnit_iff_isUnit_det _).2 (PosDef.conjTranspose_mul_self X hXinj).det_pos.ne'.isUnit
  have hRHS : 1 - B⁻¹ * Q'ᵀ * (Q' * B⁻¹ * B⁻¹ * Q'ᵀ)⁻¹ * (Q' * B⁻¹) =
      1 - X * (Xᴴ * X)⁻¹ * Xᴴ := by
    rw [hXH, hXdef]
    simp only [Matrix.mul_assoc]
  rw [hRHS]
  set R := 1 - X * (Xᴴ * X)⁻¹ * Xᴴ with hRdef
  have hR : IsStarProjection R := (isStarProjection_mul_inv_mul_conjTranspose hXX).one_sub
  -- the Gram projection of `K = Gᵀ G E`
  set E := kerBasis Q'
  set K := Gᵀ * G * E with hKdef
  have hKinj : Injective K.mulVec := injective_mulVec_transpose_mul_mul_kerBasis hGQ
  have hKH : Kᴴ = Kᵀ := conjTranspose_eq_transpose_of_trivial K
  have hKK : IsUnit (Kᴴ * K) :=
    (isUnit_iff_isUnit_det _).2 (PosDef.conjTranspose_mul_self K hKinj).det_pos.ne'.isUnit
  have hPdef : landauProjectionOf G Q' = K * (Kᴴ * K)⁻¹ * Kᴴ := by
    rw [hKH]
    rfl
  rw [hPdef]
  have hP : IsStarProjection (K * (Kᴴ * K)⁻¹ * Kᴴ) :=
    isStarProjection_mul_inv_mul_conjTranspose hKK
  -- `R` fixes the columns of `K`
  have hQE : Q' * E = 0 := by
    rw [ext_iff_mulVec]
    intro v
    rw [← mulVec_mulVec, mulVec_kerBasis_mulVec, zero_mulVec]
  have hXK : Xᴴ * K = 0 := by
    have hGG : Gᵀ * G = B - a • (Q'ᵀ * Q') := by rw [hBdef]; abel
    have e1 : B⁻¹ * (Gᵀ * G) = 1 - a • (B⁻¹ * Q'ᵀ * Q') := by
      rw [hGG, Matrix.mul_sub, nonsing_inv_mul _ hBd, Matrix.mul_smul, Matrix.mul_assoc]
    calc Xᴴ * K = Q' * (B⁻¹ * (Gᵀ * G)) * E := by
          rw [hXH, hKdef]; simp only [Matrix.mul_assoc]
      _ = Q' * E - a • (Q' * B⁻¹ * Q'ᵀ * (Q' * E)) := by
          rw [e1, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul,
            Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQE, Matrix.mul_zero, smul_zero, sub_zero]
  have hRK : R * K = K := by
    rw [hRdef, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc _ Xᴴ, hXK, Matrix.mul_zero,
      sub_zero]
  have h₁ : R * (K * (Kᴴ * K)⁻¹ * Kᴴ) = K * (Kᴴ * K)⁻¹ * Kᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRK]
  -- every vector fixed by `R` is a column combination of `K`
  have h₂ : K * (Kᴴ * K)⁻¹ * Kᴴ * R = R := by
    rw [ext_iff_mulVec]
    intro f
    set g := R *ᵥ f
    have hg : R *ᵥ g = g := by
      simp only [g, mulVec_mulVec]
      rw [hR.isIdempotentElem.eq]
    have hXg : Xᴴ *ᵥ g = 0 := by
      have h0 : (X * (Xᴴ * X)⁻¹ * Xᴴ) *ᵥ g = 0 := by
        have := hg
        rw [hRdef, sub_mulVec, one_mulVec, sub_eq_self] at this
        exact this
      exact (mul_inv_mul_conjTranspose_mulVec_eq_zero_iff hXX g).1 h0
    set l := B⁻¹ *ᵥ g
    have hl : Q' *ᵥ l = 0 := by
      rw [hXH, ← mulVec_mulVec] at hXg
      exact hXg
    have hBl : B *ᵥ l = g := by
      simp only [l, mulVec_mulVec, mul_nonsing_inv _ hBd, one_mulVec]
    have hΔl : (Gᵀ * G) *ᵥ l = g := by
      have hQQ : (Q'ᵀ * Q') *ᵥ l = 0 := by rw [← mulVec_mulVec, hl, mulVec_zero]
      have e : B *ᵥ l = (Gᵀ * G) *ᵥ l := by
        rw [hBdef, add_mulVec, smul_mulVec, hQQ, smul_zero, add_zero]
      rw [← e, hBl]
    obtain ⟨c, hc⟩ := exists_kerBasis_mulVec_eq Q' hl
    have hgK : g = K *ᵥ c := by
      rw [← hΔl, ← hc, hKdef, mulVec_mulVec]
    rw [← mulVec_mulVec]
    change (K * (Kᴴ * K)⁻¹ * Kᴴ) *ᵥ g = g
    rw [hgK, mulVec_mulVec, mul_inv_mul_conjTranspose_mul_self hKK]
  exact (eq_of_isStarProjection_of_mul_eq hP hR h₁ h₂)

end Matrix
