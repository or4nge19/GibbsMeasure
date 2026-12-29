/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.LandauWard
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.MapStarRingEndInv

/-!
# The Ward split of a doubly constrained Green matrix, as matrix identities

Under the Ward identities `T P = D R`, `Q P = 0`, `R Dᴴ P = R`, `P R = P`, the matrix
`𝔊 = (1 - H Q) T⁻¹ - P Pᴴ` (`H = constrainedMinimizer T⁻¹ Q`) has `Q 𝔊 = 0`, `R Dᴴ 𝔊 = 0` and
inverts `T` up to `Qᴴ (·)` and `(R Dᴴ)ᴴ (·)`.

* `Matrix.mul_constrainedGreen_eq_of_ward`: the three identities;
* `Matrix.mul_constrainedGreen_pullbackGaugeForm_eq`: the same at the gauge-fixed pulled-back form
  `T_F = Πᴴ F Π + D R Dᴴ + Qᴴ W Q`, `P = D g R`;
* `Matrix.dotProduct_mulVec_mulVec_eq_of_mul_eq_sub`,
  `Matrix.dotProduct_mulVec_mulVec_eq_of_ward_add`: for real constraints, `𝔊` inverts `T` (and the
  unpenalised form) on their common kernel in the bilinear dot product.
* `Matrix.mul_conjTranspose_mul_constrainedMinimizer_inv_eq_zero_of_ward`: `R Dᴴ H = 0`;
* `Matrix.dotProduct_mulVec_constrainedMinimizer_inv_mulVec_eq_zero`: `H b` is orthogonal to
  `ker Q` for the form `Δ` of `T = Δ + K + Qᴴ W Q` when `K H = 0`;
* `Matrix.constrainedMinimizer_inv_pullbackGaugeForm_spec`: at the gauge-fixed pulled-back form
  of `X - Y`, `Q H = 1`, `R Dᴴ H = 0` and `H b` is orthogonal to `ker Q ∩ ker (R Dᴴ)` for the
  form `Eᴴ X E - Y`, `E = 1 - D g R Dᴴ`;
* `Matrix.conjTranspose_one_sub_constrainedMinimizer_mul_mul_eq`: `(1 - H Q)ᴴ T = T (1 - H Q)`.
-/

@[expose] public section

namespace Matrix

variable {ι σ κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype κ] [DecidableEq κ]
  [CommRing K] [StarRing K]

/-- **The Ward split as matrix identities**: `Q 𝔊 = 0`, `R Dᴴ 𝔊 = 0` and
`T 𝔊 = 1 - Qᴴ (Q T⁻¹ Qᴴ)⁻¹ Q T⁻¹ - (R Dᴴ)ᴴ Pᴴ` for `𝔊 = (1 - H Q) T⁻¹ - P Pᴴ`. -/
theorem mul_constrainedGreen_eq_of_ward {T : Matrix ι ι K} {Q : Matrix κ ι K} {D : Matrix ι σ K}
    {R : Matrix σ σ K} {P : Matrix ι σ K} (hTh : Tᴴ = T) (hT : IsUnit T.det)
    (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) (hRh : Rᴴ = R) (hPR : P * R = P) (hTP : T * P = D * R)
    (hQP : Q * P = 0) (hDP : R * Dᴴ * P = R) :
    Q * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ - P * Pᴴ) = 0 ∧
      R * Dᴴ * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ - P * Pᴴ) = 0 ∧
      T * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ - P * Pᴴ) =
        1 - Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹) - (R * Dᴴ)ᴴ * Pᴴ := by
  have e0 : (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ =
      T⁻¹ - T⁻¹ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹ := by
    rw [Matrix.sub_mul, Matrix.one_mul, constrainedMinimizer]
  rw [e0]
  have hG : T⁻¹ * (D * R) = P := by
    rw [← hTP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hT, Matrix.one_mul]
  have hGh : (T⁻¹)ᴴ = T⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hTh]
  have hRDG : R * Dᴴ * T⁻¹ = Pᴴ := by
    rw [← hG, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hGh, hRh]
  have hRP : R * Pᴴ = Pᴴ := by
    have h := congrArg conjTranspose hPR
    rwa [Matrix.conjTranspose_mul, hRh] at h
  have e1 : Q * (T⁻¹ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹) = Q * T⁻¹ := by
    have e : Q * (T⁻¹ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹) =
        Q * T⁻¹ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ * (Q * T⁻¹) := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.mul_nonsing_inv _ hS, Matrix.one_mul]
  have e2 : R * Dᴴ * (T⁻¹ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹) =
      (Q * P)ᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹) := by
    rw [Matrix.conjTranspose_mul, ← hRDG]
    simp only [Matrix.mul_assoc]
  have e3 : T * (T⁻¹ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹) =
      T * T⁻¹ * (Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹)) := by simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_sub, Matrix.mul_sub, e1, ← Matrix.mul_assoc Q P, hQP, Matrix.zero_mul,
      sub_self, sub_zero]
  · rw [Matrix.mul_sub, Matrix.mul_sub, e2, hQP, Matrix.conjTranspose_zero, Matrix.zero_mul,
      sub_zero, ← Matrix.mul_assoc (R * Dᴴ) P, hDP, hRP, hRDG, sub_self]
  · rw [Matrix.mul_sub, Matrix.mul_sub, e3, Matrix.mul_nonsing_inv _ hT, Matrix.one_mul,
      ← Matrix.mul_assoc T P, hTP, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hRh]

/-- **The Ward split at the gauge-fixed pulled-back form** `T = Πᴴ F Π + D R Dᴴ + Qᴴ W Q`,
`Π = 1 - D g R Dᴴ`: `Matrix.mul_constrainedGreen_eq_of_ward` at `P = D g R`. -/
theorem mul_constrainedGreen_pullbackGaugeForm_eq [DecidableEq σ] {ς : Type*} [Fintype ς]
    {D : Matrix ι σ K} {Q' : Matrix ς σ K} {a' : Matrix ς ς K} {g R : Matrix σ σ K}
    {Q : Matrix κ ι K} (hg : (Dᴴ * D + Q'ᴴ * a' * Q') * g = 1) (hQ'gR : Q' * g * R = 0)
    (hRR : R * R = R) (hRh : Rᴴ = R) (hQD : ∀ v, Q' *ᵥ v = 0 → Q *ᵥ (D *ᵥ v) = 0)
    {F : Matrix ι ι K} {W : Matrix κ κ K} {T : Matrix ι ι K}
    (hTF : (1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) + D * R * Dᴴ + Qᴴ * W * Q = T)
    (hTh : Tᴴ = T) (hT : IsUnit T.det) (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) :
    Q * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ - D * g * R * (D * g * R)ᴴ) = 0 ∧
      R * Dᴴ * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ - D * g * R * (D * g * R)ᴴ) = 0 ∧
      T * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ - D * g * R * (D * g * R)ᴴ) =
        1 - Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹) - (R * Dᴴ)ᴴ * (D * g * R)ᴴ := by
  have hTP : T * (D * g * R) = D * R := by
    rw [← hTF]
    exact pullbackGaugeForm_mul_eq hg hQ'gR hRR hQD F W
  have hPR : D * g * R * R = D * g * R := by rw [Matrix.mul_assoc, hRR]
  have hDP : R * Dᴴ * (D * g * R) = R := by
    have e : R * Dᴴ * (D * g * R) = R * (Dᴴ * D * g * R) := by simp only [Matrix.mul_assoc]
    rw [e, conjTranspose_mul_mul_mul_eq_of_landau hg hQ'gR, hRR]
  exact mul_constrainedGreen_eq_of_ward hTh hT hS hRh hPR hTP
    (mul_mul_mul_eq_zero_of_forall_mulVec hQ'gR hQD) hDP

omit [DecidableEq κ] in
/-- If `T G = 1 - Qᴴ X - Bᴴ Y` with `Q`, `B` real, then `y ⬝ᵥ T (G f) = y ⬝ᵥ f` on
`ker Q ∩ ker B`. -/
theorem dotProduct_mulVec_mulVec_eq_of_mul_eq_sub {T G : Matrix ι ι K} {Q X : Matrix κ ι K}
    {B Y : Matrix σ ι K} (hTG : T * G = 1 - Qᴴ * X - Bᴴ * Y) (hQ : Q.map (starRingEnd K) = Q)
    (hB : B.map (starRingEnd K) = B) {y : ι → K} (hQy : Q *ᵥ y = 0) (hBy : B *ᵥ y = 0)
    (f : ι → K) : y ⬝ᵥ (T *ᵥ (G *ᵥ f)) = y ⬝ᵥ f := by
  rw [mulVec_mulVec, hTG, sub_mulVec, sub_mulVec, one_mulVec, dotProduct_sub, dotProduct_sub,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_conjTranspose_mulVec_of_map_starRingEnd hQ,
    dotProduct_conjTranspose_mulVec_of_map_starRingEnd hB, hQy, hBy, zero_dotProduct,
    zero_dotProduct, sub_zero, sub_zero]

omit [DecidableEq ι] [DecidableEq κ] in
/-- `(Δ + D R Dᴴ + Qᴴ W Q) v = Δ v` on `ker Q ∩ ker (R Dᴴ)`. -/
theorem add_mul_mul_conjTranspose_add_mulVec_eq {Δ : Matrix ι ι K} {Q : Matrix κ ι K}
    {D : Matrix ι σ K} {R : Matrix σ σ K} {W : Matrix κ κ K} {v : ι → K} (hQv : Q *ᵥ v = 0)
    (hBv : (R * Dᴴ) *ᵥ v = 0) : (Δ + D * R * Dᴴ + Qᴴ * W * Q) *ᵥ v = Δ *ᵥ v := by
  rw [add_mulVec, add_mulVec, Matrix.mul_assoc D R, (mulVec_mulVec v D (R * Dᴴ)).symm, hBv,
    mulVec_zero, (mulVec_mulVec v (Qᴴ * W) Q).symm, hQv, mulVec_zero, add_zero, add_zero]

omit [DecidableEq κ] in
/-- **The Ward split inverts the form on the tangent space, bilinearly**: for real `Q`, `R Dᴴ`
killing `G`, `y ⬝ᵥ Δ (G f) = y ⬝ᵥ f` on `ker Q ∩ ker (R Dᴴ)`. -/
theorem dotProduct_mulVec_mulVec_eq_of_ward_add {Δ G : Matrix ι ι K} {Q X : Matrix κ ι K}
    {D : Matrix ι σ K} {R : Matrix σ σ K} {W : Matrix κ κ K} {Y : Matrix σ ι K}
    (hTG : (Δ + D * R * Dᴴ + Qᴴ * W * Q) * G = 1 - Qᴴ * X - (R * Dᴴ)ᴴ * Y) (hQG : Q * G = 0)
    (hBG : R * Dᴴ * G = 0) (hQ : Q.map (starRingEnd K) = Q)
    (hB : (R * Dᴴ).map (starRingEnd K) = R * Dᴴ) {y : ι → K} (hQy : Q *ᵥ y = 0)
    (hBy : (R * Dᴴ) *ᵥ y = 0) (f : ι → K) : y ⬝ᵥ (Δ *ᵥ (G *ᵥ f)) = y ⬝ᵥ f := by
  have hQf : Q *ᵥ (G *ᵥ f) = 0 := by rw [mulVec_mulVec, hQG, zero_mulVec]
  have hBf : (R * Dᴴ) *ᵥ (G *ᵥ f) = 0 := by rw [mulVec_mulVec, hBG, zero_mulVec]
  rw [← add_mul_mul_conjTranspose_add_mulVec_eq (Δ := Δ) (W := W) hQf hBf]
  exact dotProduct_mulVec_mulVec_eq_of_mul_eq_sub hTG hQ hB hQy hBy f

/-- **The constrained minimiser stays in the gauge under the Ward identity**: if `T P = D R`,
`Q P = 0`, `T` and `R` are Hermitian and `T` is invertible, then `R Dᴴ H = 0` for
`H = constrainedMinimizer T⁻¹ Q`. -/
theorem mul_conjTranspose_mul_constrainedMinimizer_inv_eq_zero_of_ward {T : Matrix ι ι K}
    {Q : Matrix κ ι K} {D : Matrix ι σ K} {R : Matrix σ σ K} {P : Matrix ι σ K} (hTh : Tᴴ = T)
    (hT : IsUnit T.det) (hRh : Rᴴ = R) (hTP : T * P = D * R) (hQP : Q * P = 0) :
    R * Dᴴ * constrainedMinimizer T⁻¹ Q = 0 := by
  have hG : T⁻¹ * (D * R) = P := by
    rw [← hTP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hT, Matrix.one_mul]
  have hGh : (T⁻¹)ᴴ = T⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hTh]
  have hRDG : R * Dᴴ * T⁻¹ = Pᴴ := by
    rw [← hG, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hGh, hRh]
  have e : R * Dᴴ * constrainedMinimizer T⁻¹ Q = R * Dᴴ * T⁻¹ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ := by
    simp only [constrainedMinimizer, Matrix.mul_assoc]
  rw [e, hRDG, ← Matrix.conjTranspose_mul, hQP, Matrix.conjTranspose_zero, Matrix.zero_mul]

/-- **The constrained minimiser is orthogonal to the kernel of a real constraint**: if
`T = Δ + K + Qᴴ W Q` is invertible, `Q T⁻¹ Qᴴ` is invertible, `K H = 0` for
`H = constrainedMinimizer T⁻¹ Q` and `Q` is real, then `y ⬝ᵥ Δ (H b) = 0` whenever `Q y = 0`. -/
theorem dotProduct_mulVec_constrainedMinimizer_inv_mulVec_eq_zero {T Δ Kg : Matrix ι ι K}
    {Q : Matrix κ ι K} {W : Matrix κ κ K} (hT : IsUnit T.det) (hS : IsUnit (Q * T⁻¹ * Qᴴ).det)
    (hTeq : T = Δ + Kg + Qᴴ * W * Q) (hK : Kg * constrainedMinimizer T⁻¹ Q = 0)
    (hQ : Q.map (starRingEnd K) = Q) {y : ι → K} (hy : Q *ᵥ y = 0) (b : κ → K) :
    y ⬝ᵥ (Δ *ᵥ (constrainedMinimizer T⁻¹ Q *ᵥ b)) = 0 := by
  rw [mulVec_mulVec, mul_constrainedMinimizer_inv_eq_of_eq_add hT hS hTeq hK, ← mulVec_mulVec,
    dotProduct_conjTranspose_mulVec_of_map_starRingEnd hQ, hy, zero_dotProduct]

omit [DecidableEq ι] in
/-- For a real `E` fixing `y` and `u`, `y ⬝ᵥ (Eᴴ X E) u = y ⬝ᵥ X u`. -/
theorem dotProduct_conjTranspose_mul_mul_mulVec_eq_of_map_starRingEnd {E X : Matrix ι ι K}
    (hE : E.map (starRingEnd K) = E) {y u : ι → K} (hy : E *ᵥ y = y) (hu : E *ᵥ u = u) :
    y ⬝ᵥ ((Eᴴ * X * E) *ᵥ u) = y ⬝ᵥ (X *ᵥ u) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, hu, dotProduct_conjTranspose_mulVec_of_map_starRingEnd hE,
    hy]

/-- **The constrained minimiser of the gauge-fixed pulled-back form**: for the Landau data
`(D, Q', a', g, R)`, a constraint `Q` killing the gauge directions of `ker Q'`, `E = 1 - D g R Dᴴ`
real and `T = Eᴴ (X - Y) E + D R Dᴴ + Qᴴ W Q` Hermitian with `T` and `Q T⁻¹ Qᴴ` invertible, the
minimiser `H = constrainedMinimizer T⁻¹ Q` of a real `Q` has `Q H = 1`, `R Dᴴ H = 0`, and
`y ⬝ᵥ (Eᴴ X E - Y) (H b) = 0` for `Q y = 0 = R Dᴴ y`. -/
theorem constrainedMinimizer_inv_pullbackGaugeForm_spec [DecidableEq σ] {ς : Type*} [Fintype ς]
    {D : Matrix ι σ K} {Q' : Matrix ς σ K} {a' : Matrix ς ς K} {g R : Matrix σ σ K}
    {Q : Matrix κ ι K} (hg : (Dᴴ * D + Q'ᴴ * a' * Q') * g = 1) (hQ'gR : Q' * g * R = 0)
    (hRR : R * R = R) (hRh : Rᴴ = R) (hQD : ∀ v, Q' *ᵥ v = 0 → Q *ᵥ (D *ᵥ v) = 0)
    {E X Y T : Matrix ι ι K} {W : Matrix κ κ K} (hE : 1 - D * g * R * Dᴴ = E)
    (hTF : Eᴴ * (X - Y) * E + D * R * Dᴴ + Qᴴ * W * Q = T) (hTh : Tᴴ = T) (hT : IsUnit T.det)
    (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) (hQr : Q.map (starRingEnd K) = Q)
    (hEr : E.map (starRingEnd K) = E) :
    Q * constrainedMinimizer T⁻¹ Q = 1 ∧ R * Dᴴ * constrainedMinimizer T⁻¹ Q = 0 ∧
      ∀ y, Q *ᵥ y = 0 → (R * Dᴴ) *ᵥ y = 0 → ∀ b,
        y ⬝ᵥ ((Eᴴ * X * E - Y) *ᵥ (constrainedMinimizer T⁻¹ Q *ᵥ b)) = 0 := by
  have hTP : T * (D * g * R) = D * R := by
    rw [← hTF, ← hE]
    exact pullbackGaugeForm_mul_eq hg hQ'gR hRR hQD (X - Y) W
  have hRD := mul_conjTranspose_mul_constrainedMinimizer_inv_eq_zero_of_ward hTh hT hRh hTP
    (mul_mul_mul_eq_zero_of_forall_mulVec hQ'gR hQD)
  refine ⟨mul_constrainedMinimizer hS, hRD, fun y hy hRy b ↦ ?_⟩
  have hfix : ∀ z, (R * Dᴴ) *ᵥ z = 0 → E *ᵥ z = z := fun z hz ↦ by
    rw [← hE, sub_mulVec, one_mulVec, Matrix.mul_assoc (D * g) R Dᴴ, ← mulVec_mulVec, hz,
      mulVec_zero, sub_zero]
  have hu : (R * Dᴴ) *ᵥ (constrainedMinimizer T⁻¹ Q *ᵥ b) = 0 := by
    rw [mulVec_mulVec, hRD, zero_mulVec]
  have hK : D * R * Dᴴ * constrainedMinimizer T⁻¹ Q = 0 := by
    rw [Matrix.mul_assoc (D * R) Dᴴ, Matrix.mul_assoc D R, ← Matrix.mul_assoc R Dᴴ, hRD,
      Matrix.mul_zero]
  have h0 := dotProduct_mulVec_constrainedMinimizer_inv_mulVec_eq_zero hT hS hTF.symm hK hQr hy b
  rw [Matrix.mul_sub Eᴴ X Y, Matrix.sub_mul (Eᴴ * X) (Eᴴ * Y) E, sub_mulVec, dotProduct_sub,
    dotProduct_conjTranspose_mul_mul_mulVec_eq_of_map_starRingEnd (X := Y) hEr (hfix y hRy)
      (hfix _ hu)] at h0
  rw [sub_mulVec, dotProduct_sub]
  exact h0

/-- **The projection `1 - H Q` is self-adjoint for the form `T`**: `(1 - H Q)ᴴ T = T (1 - H Q)`
for `T` Hermitian and invertible, `H = constrainedMinimizer T⁻¹ Q`. -/
theorem conjTranspose_one_sub_constrainedMinimizer_mul_mul_eq {T : Matrix ι ι K}
    (hTh : Tᴴ = T) (hT : IsUnit T.det) (Q : Matrix κ ι K) :
    (1 - constrainedMinimizer T⁻¹ Q * Q)ᴴ * T = T * (1 - constrainedMinimizer T⁻¹ Q * Q) := by
  have hGh : (T⁻¹).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_nonsing_inv, hTh]
  have hHQ := conjTranspose_constrainedMinimizer_mul_mul_inv (Q := Q) hGh
    (isUnit_nonsing_inv_det T hT)
  rw [nonsing_inv_nonsing_inv T hT] at hHQ
  rw [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.one_mul, hHQ, Matrix.mul_sub,
    Matrix.mul_one]

/-- **`T⁻¹` intertwines `1 - H Q` and its adjoint**: `(1 - H Q) T⁻¹ = T⁻¹ (1 - H Q)ᴴ` for `T`
Hermitian and invertible, `H = constrainedMinimizer T⁻¹ Q`. -/
theorem one_sub_constrainedMinimizer_mul_mul_inv_eq {T : Matrix ι ι K} (hTh : Tᴴ = T)
    (hT : IsUnit T.det) (Q : Matrix κ ι K) :
    (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ = T⁻¹ * (1 - constrainedMinimizer T⁻¹ Q * Q)ᴴ := by
  have h := conjTranspose_one_sub_constrainedMinimizer_mul_mul_eq hTh hT Q
  calc (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹
      = T⁻¹ * (T * (1 - constrainedMinimizer T⁻¹ Q * Q)) * T⁻¹ := by
        rw [← Matrix.mul_assoc T⁻¹ T, nonsing_inv_mul T hT, Matrix.one_mul]
    _ = T⁻¹ * ((1 - constrainedMinimizer T⁻¹ Q * Q)ᴴ * T) * T⁻¹ := by rw [h]
    _ = T⁻¹ * (1 - constrainedMinimizer T⁻¹ Q * Q)ᴴ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv T hT, Matrix.mul_one]

end Matrix

/-- info:
'Matrix.mul_constrainedGreen_eq_of_ward'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_constrainedGreen_eq_of_ward

/-- info:
'Matrix.mul_constrainedGreen_pullbackGaugeForm_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_constrainedGreen_pullbackGaugeForm_eq

/-- info:
'Matrix.dotProduct_mulVec_mulVec_eq_of_mul_eq_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.dotProduct_mulVec_mulVec_eq_of_mul_eq_sub

/-- info:
'Matrix.add_mul_mul_conjTranspose_add_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.add_mul_mul_conjTranspose_add_mulVec_eq

/-- info:
'Matrix.dotProduct_mulVec_mulVec_eq_of_ward_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.dotProduct_mulVec_mulVec_eq_of_ward_add

/-- info:
'Matrix.mul_conjTranspose_mul_constrainedMinimizer_inv_eq_zero_of_ward'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_conjTranspose_mul_constrainedMinimizer_inv_eq_zero_of_ward

/-- info:
'Matrix.dotProduct_mulVec_constrainedMinimizer_inv_mulVec_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.dotProduct_mulVec_constrainedMinimizer_inv_mulVec_eq_zero

/-- info:
'Matrix.dotProduct_conjTranspose_mul_mul_mulVec_eq_of_map_starRingEnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.dotProduct_conjTranspose_mul_mul_mulVec_eq_of_map_starRingEnd

/-- info:
'Matrix.constrainedMinimizer_inv_pullbackGaugeForm_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.constrainedMinimizer_inv_pullbackGaugeForm_spec

/-- info:
'Matrix.conjTranspose_one_sub_constrainedMinimizer_mul_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.conjTranspose_one_sub_constrainedMinimizer_mul_mul_eq

/-- info:
'Matrix.one_sub_constrainedMinimizer_mul_mul_inv_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.one_sub_constrainedMinimizer_mul_mul_inv_eq
