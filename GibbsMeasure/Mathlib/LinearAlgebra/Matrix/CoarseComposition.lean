/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.Module

/-!
# Two consecutive block-spin steps

Let `G` be a fine operator, `Q₁` a first block average with reverse `Q₁'`, and `Q₂` a second one
with reverse `Q₂'`, normalized by `Q₂ Q₂' = 1`. The first block-spin step with penalty `a` has the
propagator `S = F⁻¹`, `F = G + a Q₁'Q₁`, and the coarse operator `D = a - a² Q₁ S Q₁'`; the second,
with penalty `b`, has `Γ = K⁻¹`, `K = D + b Q₂'Q₂`, and the coarse operator `b - b² Q₂ Γ Q₂'`.
The two steps compose to one step with the composed averages `Q₂ Q₁`, `Q₁' Q₂'` and the penalty
`ā = a b / (a + b)`, whose fine operator is `F⁺ = G + ā Q₁'Q₂'Q₂Q₁`.

`F⁺` and `K` are the two Schur complements of the block matrix with diagonal blocks `a + bP` and
`F`, `P = Q₂'Q₂`, and off-diagonal blocks `-a Q₁`, `-a Q₁'`; the inverse of `a + bP` is
`𝓑 = a⁻¹ (1 - P) + (a + b)⁻¹ P` (`penaltyInverse`).

* `isUnit_det_coarseComposition`: if `F` and `K` are invertible, so is `F⁺`
  (`det_penalty_mul_det_coarseComposition`: `det (a + bP) det F⁺ = det F det K`);
* `inv_coarseComposition_eq`, `inv_coarse_add_eq`:
  `F⁺⁻¹ = S + a² S Q₁' Γ Q₁ S` and `Γ = 𝓑 + a² 𝓑 Q₁ F⁺⁻¹ Q₁' 𝓑`;
* `coarse_coarse_eq`: the coarse operators compose,
  `b - b² Q₂ Γ Q₂' = ā - ā² (Q₂ Q₁) F⁺⁻¹ (Q₁' Q₂')`;
* `field_mul_field_eq`: so do the field maps,
  `(a S Q₁') (b Γ Q₂') = ā F⁺⁻¹ (Q₁' Q₂')`, and the left field maps (`field_mul_field_eq'`),
  `(b Q₂ Γ) (a Q₁ S) = ā (Q₂ Q₁) F⁺⁻¹`.

No invertibility of `G` is assumed: the identities hold on the domain of the two propagators.
The algebra of the two Schur complements, for abstract matrices, is
`mul_mul_eq_mul_mul_of_schur`, `mul_eq_mul_of_schur` (and their left forms),
`mul_add_eq_one_of_schur` and `mul_add_eq_one_of_schur'`.
-/

@[expose] public section

open Matrix

namespace Matrix

variable {𝕜 : Type*} [Field 𝕜] {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
  [DecidableEq n] [DecidableEq m] [DecidableEq p]

/-! ### The two Schur complements -/

section Schur

variable {F F' S Sg : Matrix n n 𝕜} {K Bi B Γ : Matrix m m 𝕜} {Q : Matrix m n 𝕜}
  {Q' : Matrix n m 𝕜} {c : 𝕜}

/-- The second Schur complement maps the field of the first: `F' S Q' = Q' B K`, for
`K = Bi - c Q S Q'`, `F' = F - c Q' B Q`, `F S = 1`, `B Bi = 1`. -/
theorem mul_mul_eq_mul_mul_of_schur (hK : K = Bi - c • (Q * S * Q'))
    (hF' : F' = F - c • (Q' * B * Q)) (hFS : F * S = 1) (hB : B * Bi = 1) :
    F' * (S * Q') = Q' * B * K := by
  have h : Q' * B * Bi = Q' := by rw [Matrix.mul_assoc, hB, Matrix.mul_one]
  rw [hK, hF', Matrix.sub_mul, ← Matrix.mul_assoc F, hFS, Matrix.one_mul, Matrix.mul_sub, h]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

/-- **The field identity of two Schur complements**: `S Q' Γ = Sg Q' B`, for `Γ = K⁻¹`,
`Sg = F'⁻¹`. -/
theorem mul_eq_mul_of_schur (hK : K = Bi - c • (Q * S * Q'))
    (hF' : F' = F - c • (Q' * B * Q)) (hFS : F * S = 1) (hB : B * Bi = 1)
    (hSg : Sg * F' = 1) (hΓ : K * Γ = 1) :
    S * Q' * Γ = Sg * Q' * B := by
  have h := mul_mul_eq_mul_mul_of_schur hK hF' hFS hB
  calc S * Q' * Γ = Sg * (F' * (S * Q')) * Γ := by
        rw [← Matrix.mul_assoc Sg, hSg, Matrix.one_mul, Matrix.mul_assoc]
    _ = Sg * Q' * B := by
        rw [h, Matrix.mul_assoc, Matrix.mul_assoc, hΓ, Matrix.mul_one, Matrix.mul_assoc]

/-- **The first block inverse**: `Sg = S + c S Q' Γ Q S`, the inverse of the second Schur
complement `F' = F - c Q' B Q`. -/
theorem mul_add_eq_one_of_schur (hK : K = Bi - c • (Q * S * Q'))
    (hF' : F' = F - c • (Q' * B * Q)) (hFS : F * S = 1) (hB : B * Bi = 1)
    (hΓ : K * Γ = 1) :
    F' * (S + c • (S * Q' * Γ * Q * S)) = 1 := by
  have h := mul_mul_eq_mul_mul_of_schur hK hF' hFS hB
  have h2 : F' * (S * Q' * Γ * Q * S) = Q' * B * Q * S := by
    rw [show S * Q' * Γ * Q * S = (S * Q') * (Γ * (Q * S)) by simp only [Matrix.mul_assoc],
      ← Matrix.mul_assoc, h, Matrix.mul_assoc, ← Matrix.mul_assoc K, hΓ, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have h1 : F' * S = 1 - c • (Q' * B * Q * S) := by
    rw [hF', Matrix.sub_mul, hFS, Matrix.smul_mul]
  rw [Matrix.mul_add, Matrix.mul_smul, h2, h1, sub_add_cancel]

/-- **The second block inverse**: `Γ = B + c B Q Sg Q' B`, the inverse of the first Schur
complement `K = Bi - c Q S Q'`. -/
theorem mul_add_eq_one_of_schur' (hc : c ≠ 0) (hK : K = Bi - c • (Q * S * Q'))
    (hF' : F' = F - c • (Q' * B * Q)) (hSF : S * F = 1) (hB : Bi * B = 1)
    (hSg : F' * Sg = 1) :
    K * (B + c • (B * Q * Sg * Q' * B)) = 1 := by
  have hQBQ : c • (Q' * B * Q) = F - F' := by rw [hF', sub_sub_cancel]
  have e1 : Q * S * Q' * B * Q * Sg = c⁻¹ • (Q * Sg - Q * S) := by
    have : Q' * B * Q = c⁻¹ • (F - F') := by
      rw [← hQBQ, smul_smul, inv_mul_cancel₀ hc, one_smul]
    calc Q * S * Q' * B * Q * Sg = Q * S * (Q' * B * Q) * Sg := by simp only [Matrix.mul_assoc]
      _ = c⁻¹ • (Q * Sg - Q * S) := by
        rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_assoc Q S F, hSF, Matrix.mul_one, Matrix.mul_assoc (Q * S), hSg,
          Matrix.mul_one]
  have e2 : Bi * (B * Q * Sg * Q' * B) = Q * Sg * Q' * B := by
    simp only [← Matrix.mul_assoc, hB, Matrix.one_mul]
  have e3 : Q * S * Q' * (B * Q * Sg * Q' * B) = c⁻¹ • (Q * Sg * Q' * B - Q * S * Q' * B) := by
    calc Q * S * Q' * (B * Q * Sg * Q' * B) = Q * S * Q' * B * Q * Sg * Q' * B := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [e1, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.sub_mul]
  rw [hK, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hB, Matrix.mul_smul, e2,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc (Q * S) Q' B, e3]
  simp only [smul_sub, smul_smul, Matrix.mul_assoc, mul_inv_cancel₀ hc, mul_one]
  abel

/-- The first Schur complement maps the left field of the second: `Q S F' = K B Q`. -/
theorem mul_mul_eq_mul_mul_of_schur' (hK : K = Bi - c • (Q * S * Q'))
    (hF' : F' = F - c • (Q' * B * Q)) (hSF : S * F = 1) (hB : Bi * B = 1) :
    Q * S * F' = K * B * Q := by
  have h : Bi * B * Q = Q := by rw [hB, Matrix.one_mul]
  rw [hK, hF', Matrix.mul_sub, Matrix.mul_assoc Q S F, hSF, Matrix.mul_one, Matrix.sub_mul,
    Matrix.sub_mul, h]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

/-- **The left field identity of two Schur complements**: `Γ Q S = B Q Sg`. -/
theorem mul_eq_mul_of_schur' (hK : K = Bi - c • (Q * S * Q'))
    (hF' : F' = F - c • (Q' * B * Q)) (hSF : S * F = 1) (hB : Bi * B = 1)
    (hSg : F' * Sg = 1) (hΓ : Γ * K = 1) :
    Γ * Q * S = B * Q * Sg := by
  have h := mul_mul_eq_mul_mul_of_schur' hK hF' hSF hB
  calc Γ * Q * S = Γ * (Q * S * F') * Sg := by
        simp only [Matrix.mul_assoc]; rw [hSg, Matrix.mul_one]
    _ = B * Q * Sg := by
        rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hΓ, Matrix.one_mul]

end Schur

/-! ### Two block-spin steps -/

section Composition

variable {G : Matrix n n 𝕜} {Q₁ : Matrix m n 𝕜} {Q₁' : Matrix n m 𝕜} {Q₂ : Matrix p m 𝕜}
  {Q₂' : Matrix m p 𝕜} {a b : 𝕜}

variable (Q₂ Q₂' a b) in
/-- The inverse `𝓑 = a⁻¹ (1 - P) + (a + b)⁻¹ P` of the penalty `a + b P`, `P = Q₂'Q₂`. -/
def penaltyInverse : Matrix m m 𝕜 :=
  a⁻¹ • (1 - Q₂' * Q₂) + (a + b)⁻¹ • (Q₂' * Q₂)

omit [DecidableEq m] in
theorem mul_mul_self_of_mul_eq_one (hQ : Q₂ * Q₂' = 1) :
    Q₂' * Q₂ * (Q₂' * Q₂) = Q₂' * Q₂ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q₂, hQ, Matrix.one_mul]

theorem penaltyInverse_mul (ha : a ≠ 0) (hab : a + b ≠ 0) (hQ : Q₂ * Q₂' = 1) :
    penaltyInverse Q₂ Q₂' a b * (a • 1 + b • (Q₂' * Q₂)) = 1 := by
  have hP := mul_mul_self_of_mul_eq_one hQ
  simp only [penaltyInverse, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hP, smul_sub, smul_smul, smul_add]
  match_scalars <;> (field_simp; try ring)

theorem mul_penaltyInverse (ha : a ≠ 0) (hab : a + b ≠ 0) (hQ : Q₂ * Q₂' = 1) :
    (a • 1 + b • (Q₂' * Q₂)) * penaltyInverse Q₂ Q₂' a b = 1 := by
  have hP := mul_mul_self_of_mul_eq_one hQ
  simp only [penaltyInverse, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP, smul_sub, smul_smul, smul_add]
  match_scalars <;> (field_simp; try ring)

theorem mul_penaltyInverse_eq (hQ : Q₂ * Q₂' = 1) :
    Q₂ * penaltyInverse Q₂ Q₂' a b = (a + b)⁻¹ • Q₂ := by
  have h : Q₂ * (Q₂' * Q₂) = Q₂ := by rw [← Matrix.mul_assoc, hQ, Matrix.one_mul]
  simp only [penaltyInverse, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, h,
    sub_self, smul_zero, zero_add]

theorem penaltyInverse_mul_eq (hQ : Q₂ * Q₂' = 1) :
    penaltyInverse Q₂ Q₂' a b * Q₂' = (a + b)⁻¹ • Q₂' := by
  have h : Q₂' * Q₂ * Q₂' = Q₂' := by rw [Matrix.mul_assoc, hQ, Matrix.mul_one]
  simp only [penaltyInverse, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, h,
    sub_self, smul_zero, zero_add]

omit [Fintype n] [DecidableEq n] [DecidableEq p] in
/-- The composed fine operator is the second Schur complement:
`F - a² Q₁' 𝓑 Q₁ = G + ā Q₁'Q₂'Q₂Q₁`. -/
theorem sub_smul_penaltyInverse_eq (ha : a ≠ 0) (hab : a + b ≠ 0) :
    G + a • (Q₁' * Q₁) - a ^ 2 • (Q₁' * penaltyInverse Q₂ Q₂' a b * Q₁) =
      G + (a * b / (a + b)) • (Q₁' * Q₂' * (Q₂ * Q₁)) := by
  simp only [penaltyInverse, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_add, smul_sub, smul_smul,
    Matrix.mul_assoc]
  match_scalars <;> (field_simp; try ring)

omit [DecidableEq p] in
/-- The first coarse step plus the second penalty is the first Schur complement. -/
theorem coarse_add_smul_eq :
    a • (1 : Matrix m m 𝕜) - a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') + b • (Q₂' * Q₂) =
      (a • 1 + b • (Q₂' * Q₂)) - a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') := by
  abel

/-- **The determinants of the two Schur complements**: `det (a + bP) det F⁺ = det F det K`. -/
theorem det_penalty_mul_det_coarseComposition (ha : a ≠ 0) (hab : a + b ≠ 0) (hQ : Q₂ * Q₂' = 1)
    (hF : IsUnit (G + a • (Q₁' * Q₁)).det) :
    (a • (1 : Matrix m m 𝕜) + b • (Q₂' * Q₂)).det *
        (G + (a * b / (a + b)) • (Q₁' * Q₂' * (Q₂ * Q₁))).det =
      (G + a • (Q₁' * Q₁)).det *
        (a • (1 : Matrix m m 𝕜) - a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') +
          b • (Q₂' * Q₂)).det := by
  set F := G + a • (Q₁' * Q₁)
  set Bi : Matrix m m 𝕜 := a • 1 + b • (Q₂' * Q₂)
  let _ : Invertible F := invertibleOfIsUnitDet F hF
  let _ : Invertible Bi := invertibleOfRightInverse Bi _ (mul_penaltyInverse ha hab hQ)
  have hBinv : ⅟Bi = penaltyInverse Q₂ Q₂' a b := by
    rw [invOf_eq_nonsing_inv]
    exact inv_eq_right_inv (mul_penaltyInverse ha hab hQ)
  have h1 := det_fromBlocks₁₁ Bi (-(a • Q₁)) (-(a • Q₁')) F
  have h2 := det_fromBlocks₂₂ Bi (-(a • Q₁)) (-(a • Q₁')) F
  rw [h1, hBinv] at h2
  rw [invOf_eq_nonsing_inv] at h2
  have e1 : F - -(a • Q₁') * penaltyInverse Q₂ Q₂' a b * -(a • Q₁) =
      G + (a * b / (a + b)) • (Q₁' * Q₂' * (Q₂ * Q₁)) := by
    rw [← sub_smul_penaltyInverse_eq ha hab]
    simp only [F, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
      smul_neg, smul_smul, sq, Matrix.mul_assoc]
  have e2 : Bi - -(a • Q₁) * F⁻¹ * -(a • Q₁') =
      a • (1 : Matrix m m 𝕜) - a ^ 2 • (Q₁ * F⁻¹ * Q₁') + b • (Q₂' * Q₂) := by
    rw [coarse_add_smul_eq]
    simp only [Bi, F, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
      smul_neg, smul_smul, sq, Matrix.mul_assoc]
  rw [e1, e2] at h2
  exact h2

/-- **The composed propagator exists** whenever the two propagators do. -/
theorem isUnit_det_coarseComposition (ha : a ≠ 0) (hab : a + b ≠ 0) (hQ : Q₂ * Q₂' = 1)
    (hF : IsUnit (G + a • (Q₁' * Q₁)).det)
    (hK : IsUnit (a • (1 : Matrix m m 𝕜) - a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') +
      b • (Q₂' * Q₂)).det) :
    IsUnit (G + (a * b / (a + b)) • (Q₁' * Q₂' * (Q₂ * Q₁))).det := by
  have h := det_penalty_mul_det_coarseComposition ha hab hQ hF
  have hBi : (a • (1 : Matrix m m 𝕜) + b • (Q₂' * Q₂)).det ≠ 0 := by
    intro h0
    have := congrArg det (mul_penaltyInverse ha hab hQ)
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  rw [isUnit_iff_ne_zero] at hF hK ⊢
  intro h0
  rw [h0, mul_zero] at h
  exact mul_ne_zero hF hK h.symm

/-- **The composed propagator**:
`F⁺⁻¹ = S + a² S Q₁' Γ Q₁ S`. -/
theorem inv_coarseComposition_eq (ha : a ≠ 0) (hab : a + b ≠ 0) (hQ : Q₂ * Q₂' = 1)
    (hF : IsUnit (G + a • (Q₁' * Q₁)).det)
    (hK : IsUnit (a • (1 : Matrix m m 𝕜) - a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') +
      b • (Q₂' * Q₂)).det) :
    (G + (a * b / (a + b)) • (Q₁' * Q₂' * (Q₂ * Q₁)))⁻¹ =
      (G + a • (Q₁' * Q₁))⁻¹ + a ^ 2 • ((G + a • (Q₁' * Q₁))⁻¹ * Q₁' *
        (a • (1 : Matrix m m 𝕜) - a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') +
          b • (Q₂' * Q₂))⁻¹ * Q₁ * (G + a • (Q₁' * Q₁))⁻¹) := by
  refine inv_eq_right_inv (mul_add_eq_one_of_schur (coarse_add_smul_eq)
    (sub_smul_penaltyInverse_eq ha hab).symm (mul_nonsing_inv _ hF)
    (penaltyInverse_mul ha hab hQ) (mul_nonsing_inv _ hK))

/-- **The second-step propagator**:
`Γ = 𝓑 + a² 𝓑 Q₁ F⁺⁻¹ Q₁' 𝓑`. -/
theorem inv_coarse_add_eq (ha : a ≠ 0) (hab : a + b ≠ 0) (hQ : Q₂ * Q₂' = 1)
    (hF : IsUnit (G + a • (Q₁' * Q₁)).det)
    (hK : IsUnit (a • (1 : Matrix m m 𝕜) - a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') +
      b • (Q₂' * Q₂)).det) :
    (a • (1 : Matrix m m 𝕜) - a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') +
        b • (Q₂' * Q₂))⁻¹ =
      penaltyInverse Q₂ Q₂' a b + a ^ 2 • (penaltyInverse Q₂ Q₂' a b * Q₁ *
        (G + (a * b / (a + b)) • (Q₁' * Q₂' * (Q₂ * Q₁)))⁻¹ * Q₁' *
          penaltyInverse Q₂ Q₂' a b) := by
  refine inv_eq_right_inv (mul_add_eq_one_of_schur' (pow_ne_zero 2 ha) coarse_add_smul_eq
    (sub_smul_penaltyInverse_eq ha hab).symm (nonsing_inv_mul _ hF)
    (mul_penaltyInverse ha hab hQ)
    (mul_nonsing_inv _ (isUnit_det_coarseComposition ha hab hQ hF hK)))

/-- **Two coarse steps compose**:
`b - b² Q₂ Γ Q₂' = ā - ā² (Q₂ Q₁) F⁺⁻¹ (Q₁' Q₂')`, `ā = a b / (a + b)`. -/
theorem coarse_coarse_eq (ha : a ≠ 0) (hab : a + b ≠ 0) (hQ : Q₂ * Q₂' = 1)
    (hF : IsUnit (G + a • (Q₁' * Q₁)).det)
    (hK : IsUnit (a • (1 : Matrix m m 𝕜) - a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') +
      b • (Q₂' * Q₂)).det) :
    b • (1 : Matrix p p 𝕜) - b ^ 2 • (Q₂ * (a • (1 : Matrix m m 𝕜) -
        a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') + b • (Q₂' * Q₂))⁻¹ * Q₂') =
      (a * b / (a + b)) • (1 : Matrix p p 𝕜) - (a * b / (a + b)) ^ 2 •
        (Q₂ * Q₁ * (G + (a * b / (a + b)) • (Q₁' * Q₂' * (Q₂ * Q₁)))⁻¹ * (Q₁' * Q₂')) := by
  rw [inv_coarse_add_eq ha hab hQ hF hK]
  set Sg := (G + (a * b / (a + b)) • (Q₁' * Q₂' * (Q₂ * Q₁)))⁻¹
  have h1 : Q₂ * penaltyInverse Q₂ Q₂' a b * Q₂' = (a + b)⁻¹ • (1 : Matrix p p 𝕜) := by
    rw [mul_penaltyInverse_eq hQ, Matrix.smul_mul, hQ]
  have h2 : Q₂ * (penaltyInverse Q₂ Q₂' a b * Q₁ * Sg * Q₁' * penaltyInverse Q₂ Q₂' a b) * Q₂' =
      ((a + b)⁻¹ * (a + b)⁻¹) • (Q₂ * Q₁ * Sg * (Q₁' * Q₂')) := by
    calc Q₂ * (penaltyInverse Q₂ Q₂' a b * Q₁ * Sg * Q₁' * penaltyInverse Q₂ Q₂' a b) * Q₂' =
        (Q₂ * penaltyInverse Q₂ Q₂' a b) * Q₁ * Sg * Q₁' *
          (penaltyInverse Q₂ Q₂' a b * Q₂') := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [mul_penaltyInverse_eq hQ, penaltyInverse_mul_eq hQ]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.add_mul, h1, Matrix.mul_smul, Matrix.smul_mul, h2]
  simp only [smul_add, smul_smul]
  match_scalars <;> (field_simp; try ring)

/-- **The field maps compose**:
`(a S Q₁') (b Γ Q₂') = ā F⁺⁻¹ (Q₁' Q₂')`. -/
theorem field_mul_field_eq (ha : a ≠ 0) (hab : a + b ≠ 0) (hQ : Q₂ * Q₂' = 1)
    (hF : IsUnit (G + a • (Q₁' * Q₁)).det)
    (hK : IsUnit (a • (1 : Matrix m m 𝕜) - a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') +
      b • (Q₂' * Q₂)).det) :
    (a • ((G + a • (Q₁' * Q₁))⁻¹ * Q₁')) * (b • ((a • (1 : Matrix m m 𝕜) -
        a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') + b • (Q₂' * Q₂))⁻¹ * Q₂')) =
      (a * b / (a + b)) • ((G + (a * b / (a + b)) • (Q₁' * Q₂' * (Q₂ * Q₁)))⁻¹ * (Q₁' * Q₂')) := by
  have hSg := isUnit_det_coarseComposition ha hab hQ hF hK
  have h := mul_eq_mul_of_schur coarse_add_smul_eq (sub_smul_penaltyInverse_eq ha hab).symm
    (mul_nonsing_inv _ hF) (penaltyInverse_mul ha hab hQ) (nonsing_inv_mul _ hSg)
    (mul_nonsing_inv _ hK)
  calc (a • ((G + a • (Q₁' * Q₁))⁻¹ * Q₁')) * (b • ((a • (1 : Matrix m m 𝕜) -
        a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') + b • (Q₂' * Q₂))⁻¹ * Q₂')) =
      (a * b) • ((G + a • (Q₁' * Q₁))⁻¹ * Q₁' * (a • (1 : Matrix m m 𝕜) -
        a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') + b • (Q₂' * Q₂))⁻¹ * Q₂') := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm b a]
    _ = (a * b) • ((G + (a * b / (a + b)) • (Q₁' * Q₂' * (Q₂ * Q₁)))⁻¹ * Q₁' *
          (penaltyInverse Q₂ Q₂' a b * Q₂')) := by
        rw [h, Matrix.mul_assoc _ (penaltyInverse Q₂ Q₂' a b)]
    _ = _ := by
        rw [penaltyInverse_mul_eq hQ, Matrix.mul_smul, smul_smul, div_eq_mul_inv,
          Matrix.mul_assoc]

/-- **The left field maps compose**: `(b Q₂ Γ) (a Q₁ S) = ā (Q₂ Q₁) F⁺⁻¹`, the transposed form of
`field_mul_field_eq` (the reconstruction rows of the barred fields). -/
theorem field_mul_field_eq' (ha : a ≠ 0) (hab : a + b ≠ 0) (hQ : Q₂ * Q₂' = 1)
    (hF : IsUnit (G + a • (Q₁' * Q₁)).det)
    (hK : IsUnit (a • (1 : Matrix m m 𝕜) - a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') +
      b • (Q₂' * Q₂)).det) :
    (b • (Q₂ * (a • (1 : Matrix m m 𝕜) - a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') +
        b • (Q₂' * Q₂))⁻¹)) * (a • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹)) =
      (a * b / (a + b)) • (Q₂ * Q₁ * (G + (a * b / (a + b)) • (Q₁' * Q₂' * (Q₂ * Q₁)))⁻¹) := by
  have hSg := isUnit_det_coarseComposition ha hab hQ hF hK
  have h := mul_eq_mul_of_schur' coarse_add_smul_eq (sub_smul_penaltyInverse_eq ha hab).symm
    (nonsing_inv_mul _ hF) (mul_penaltyInverse ha hab hQ) (mul_nonsing_inv _ hSg)
    (nonsing_inv_mul _ hK)
  calc (b • (Q₂ * (a • (1 : Matrix m m 𝕜) - a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') +
        b • (Q₂' * Q₂))⁻¹)) * (a • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹)) =
      (a * b) • (Q₂ * ((a • (1 : Matrix m m 𝕜) - a ^ 2 • (Q₁ * (G + a • (Q₁' * Q₁))⁻¹ * Q₁') +
        b • (Q₂' * Q₂))⁻¹ * Q₁ * (G + a • (Q₁' * Q₁))⁻¹)) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    _ = (a * b) • (Q₂ * penaltyInverse Q₂ Q₂' a b * Q₁ *
          (G + (a * b / (a + b)) • (Q₁' * Q₂' * (Q₂ * Q₁)))⁻¹) := by
        rw [h]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [mul_penaltyInverse_eq hQ, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
          div_eq_mul_inv]

end Composition

end Matrix
