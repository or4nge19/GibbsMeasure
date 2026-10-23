/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ResolventWoodbury
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Accretive matrices, block inverses and recovery maps

The block-spin step of [NL1, §3] and the reconstruction of [RN1, §7] rest on four finite
identities of complex matrices, proved here at that generality:

* `re_star_dotProduct_nonsing_inv_mulVec_nonneg`: the inverse of an accretive matrix
  (`Re ⟨u, A u⟩ ≥ 0`) is accretive, since `Re ⟨v, A⁻¹ v⟩ = Re ⟨u, A u⟩` for `v = A u`.
* `coarse_mul_eq_one`, `coarse_inv_eq`, `re_star_dotProduct_coarse_inv_mulVec_ge`
  ([NL1, eq:rg-step-real-coarse-inverse]): for `G` and `F = G + b Q♯Q` invertible, the coarse
  matrix `D = b - b² Q F⁻¹ Q♯` has inverse `b⁻¹ + Q G⁻¹ Q♯` (the case `C = b⁻¹` of the Woodbury
  identity from two resolvents, `Matrix.coarse_mul_resolvent_eq_one`); for `b > 0`, `Q♯ = Qᴴ`
  and `G` accretive, `Re D⁻¹ ≥ b⁻¹`, and `re_star_dotProduct_mulVec_ge_of_inv` turns this into
  `Re ⟨v, D v⟩ ≥ b⁻¹ ‖D v‖²`; `det_coarse_eq` ([TP1, eq:term-free-block-determinant]):
  `det D = b^{|m|} det G / det F` (Sylvester's identity `Matrix.det_one_sub_mul_comm`).
* `conjTranspose_add_smul_mul_add_smul`, `sq_mul_re_le_re_star_mulVec_add_smul`,
  `isUnit_det_add_smul`, `sq_mul_re_le_re_inv` ([NL1, prop:rg-step-real-inverses,
  eq:rg-step-real-resolvent]): for `Γ` Hermitian with `Γ² = 1` and `Kᴴ = Γ K Γ`,
  `‖(K + i y Γ) v‖² = ‖K v‖² + y² ‖v‖²`, so `K + i y Γ` is invertible for `y ≠ 0` with
  `‖(K + i y Γ)⁻¹‖ ≤ |y|⁻¹`.
* `isUnit_det_of_mul_re_le`: a strictly accretive matrix (`Re ⟨v, A v⟩ ≥ c ‖v‖²`, `c > 0`) is
  invertible.
* `recovery_mul_eq_one` ([RN1, thm:reconstruction (iv)]): for `Q Q♯ = 1` and
  `F = D + μ + b Q♯ Q` invertible, `T = Q (b⁻¹ D + 1 + μ/b)` and `H = b F⁻¹ Q♯` satisfy `T H = 1`.

The operators of the papers (`D_B` the chamber Dirac operator, `Q_k` the block average,
`γ₅`) enter as hypotheses on abstract matrices: accretivity of `D_B + μ` is
`chamberDirac_add_conjTranspose_eq`, and `Q_k Q_k♯ = 1` is the normalization of the block average.

Searched (pin `d13f23b7`): `Mathlib/LinearAlgebra/Matrix/{NonsingularInverse,SchurComplement,
PosDef}.lean` (Woodbury `add_mul_mul_inv_eq_sub` needs invertibility of `A + U C V` and of `C`;
no accretivity), `rg "accretive|numericalRange"`: nothing for matrices.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), Proposition 3.1
  (`prop:rg-step-real-inverses`).
* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex`), Theorem B (iv).
-/

@[expose] public section

open Matrix

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The inverse of an accretive matrix is accretive**: `Re ⟨v, A⁻¹ v⟩ = Re ⟨u, A u⟩` for
`v = A u`. -/
theorem re_star_dotProduct_nonsing_inv_mulVec {A : Matrix n n ℂ} (hA : IsUnit A.det)
    (v : n → ℂ) :
    (star v ⬝ᵥ (A⁻¹ *ᵥ v)).re = (star (A⁻¹ *ᵥ v) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ v))).re := by
  rw [mulVec_mulVec, mul_nonsing_inv A hA, one_mulVec]
  conv_lhs => rw [← star_star (A⁻¹ *ᵥ v), star_dotProduct_star]
  exact Complex.conj_re _

/-- **Accretivity passes to the inverse**: if `Re ⟨u, A u⟩ ≥ 0` for every `u`, the same holds
for `A⁻¹`. -/
theorem re_star_dotProduct_nonsing_inv_mulVec_nonneg {A : Matrix n n ℂ} (hA : IsUnit A.det)
    (h : ∀ u, 0 ≤ (star u ⬝ᵥ (A *ᵥ u)).re) (v : n → ℂ) :
    0 ≤ (star v ⬝ᵥ (A⁻¹ *ᵥ v)).re := by
  rw [re_star_dotProduct_nonsing_inv_mulVec hA]
  exact h _

omit [DecidableEq m] [DecidableEq n] in
/-- `⟨v, Q B Qᴴ v⟩ = ⟨Qᴴ v, B Qᴴ v⟩`. -/
theorem star_dotProduct_mul_mul_conjTranspose_mulVec (Q : Matrix m n ℂ) (B : Matrix n n ℂ)
    (v : m → ℂ) :
    star v ⬝ᵥ ((Q * B * Qᴴ) *ᵥ v) = star (Qᴴ *ᵥ v) ⬝ᵥ (B *ᵥ (Qᴴ *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
    conjTranspose_conjTranspose]

/-- **The coarse inverse** ([NL1, eq:rg-step-real-coarse-inverse]): for `G` and
`F = G + b Q♯Q` invertible and `b ≠ 0`, the matrix `D = b - b² Q F⁻¹ Q♯` has inverse
`b⁻¹ + Q G⁻¹ Q♯`. -/
theorem coarse_mul_eq_one {G : Matrix n n ℂ} {Q : Matrix m n ℂ} {Q' : Matrix n m ℂ} {b : ℂ}
    (hb : b ≠ 0) (hG : IsUnit G.det) (hF : IsUnit (G + b • (Q' * Q)).det) :
    (b • (1 : Matrix m m ℂ) - b ^ 2 • (Q * (G + b • (Q' * Q))⁻¹ * Q')) *
      (b⁻¹ • (1 : Matrix m m ℂ) + Q * G⁻¹ * Q') = 1 := by
  set F := G + b • (Q' * Q)
  have e : (b • Q') * (b⁻¹ • (1 : Matrix m m ℂ)) * (b • Q) = b • (Q' * Q) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    rw [inv_mul_cancel₀ hb, mul_one]
  have h := coarse_mul_resolvent_eq_one (A := F) (Ay := G) (S := F⁻¹) (Sy := G⁻¹) (U := b • Q')
    (V := b • Q) (C := b⁻¹ • 1) (C' := b • 1) (nonsing_inv_mul F hF) (mul_nonsing_inv F hF)
    (mul_nonsing_inv G hG) (nonsing_inv_mul G hG) (by rw [e, add_sub_cancel_right])
    (by rw [smul_mul_smul_comm, Matrix.one_mul, mul_inv_cancel₀ hb, one_smul])
  convert h using 2
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    rw [show b⁻¹ * (b * (b * b⁻¹)) = 1 by field_simp, one_smul]

/-- The coarse matrix `D = b - b² Q F⁻¹ Q♯` is invertible with inverse `b⁻¹ + Q G⁻¹ Q♯`. -/
theorem coarse_inv_eq {G : Matrix n n ℂ} {Q : Matrix m n ℂ} {Q' : Matrix n m ℂ} {b : ℂ}
    (hb : b ≠ 0) (hG : IsUnit G.det) (hF : IsUnit (G + b • (Q' * Q)).det) :
    (b • (1 : Matrix m m ℂ) - b ^ 2 • (Q * (G + b • (Q' * Q))⁻¹ * Q'))⁻¹ =
      b⁻¹ • (1 : Matrix m m ℂ) + Q * G⁻¹ * Q' :=
  inv_eq_right_inv (coarse_mul_eq_one hb hG hF)

/-- **The determinant of the coarse matrix** ([TP1, eq:term-free-block-determinant]): for
`F = G + b Q♯Q` invertible, `det (b - b² Q F⁻¹ Q♯) = b^{|m|} det G / det F`, by Sylvester's
identity `det (1 - (b Q) (F⁻¹ Q♯)) = det (1 - F⁻¹ Q♯ b Q) = det (F⁻¹ G)`. -/
theorem det_coarse_eq {G : Matrix n n ℂ} {Q : Matrix m n ℂ} {Q' : Matrix n m ℂ} {b : ℂ}
    (hF : IsUnit (G + b • (Q' * Q)).det) :
    (b • (1 : Matrix m m ℂ) - b ^ 2 • (Q * (G + b • (Q' * Q))⁻¹ * Q')).det =
      b ^ Fintype.card m * G.det / (G + b • (Q' * Q)).det := by
  set F := G + b • (Q' * Q)
  have h1 : b • (1 : Matrix m m ℂ) - b ^ 2 • (Q * F⁻¹ * Q') =
      b • (1 - (b • Q) * (F⁻¹ * Q')) := by
    simp only [smul_sub, Matrix.smul_mul, smul_smul, sq, Matrix.mul_assoc]
  have h2 : 1 - F⁻¹ * Q' * (b • Q) = F⁻¹ * G := by
    have hG : G = F - b • (Q' * Q) := by simp only [F, add_sub_cancel_right]
    conv_rhs => rw [hG]
    rw [Matrix.mul_sub, nonsing_inv_mul F hF, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_assoc]
  rw [h1, det_smul, det_one_sub_mul_comm, h2, det_mul, det_nonsing_inv,
    Ring.inverse_eq_inv', div_eq_mul_inv]
  ring

/-- **`Re D⁻¹ ≥ b⁻¹`** ([NL1, eq:rg-step-real-coarse-inverse]): for `b > 0`, `Q♯ = Qᴴ` and `G`
accretive, `Re ⟨v, D⁻¹ v⟩ ≥ b⁻¹ ‖v‖²`. -/
theorem re_star_dotProduct_coarse_inv_mulVec_ge {G : Matrix n n ℂ} {Q : Matrix m n ℂ} {b : ℝ}
    (hb : 0 < b) (hG : IsUnit G.det) (hF : IsUnit (G + (b : ℂ) • (Qᴴ * Q)).det)
    (hacc : ∀ u, 0 ≤ (star u ⬝ᵥ (G *ᵥ u)).re) (v : m → ℂ) :
    b⁻¹ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((b • (1 : Matrix m m ℂ) -
      (b : ℂ) ^ 2 • (Q * (G + (b : ℂ) • (Qᴴ * Q))⁻¹ * Qᴴ))⁻¹ *ᵥ v)).re := by
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  have h := coarse_inv_eq hb' hG hF
  rw [show (b • (1 : Matrix m m ℂ)) = (b : ℂ) • 1 from (Complex.coe_smul b 1).symm, h,
    add_mulVec, dotProduct_add, Complex.add_re, smul_mulVec, one_mulVec, dotProduct_smul,
    star_dotProduct_mul_mul_conjTranspose_mulVec]
  have h2 := re_star_dotProduct_nonsing_inv_mulVec_nonneg hG hacc (Qᴴ *ᵥ v)
  have h3 : ((b : ℂ)⁻¹ • (star v ⬝ᵥ v)).re = b⁻¹ * (star v ⬝ᵥ v).re := by
    rw [smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  linarith

/-- **Strict accretivity of an inverse-accretive matrix**: if `Re ⟨w, D⁻¹ w⟩ ≥ c ‖w‖²`, then
`Re ⟨v, D v⟩ ≥ c ‖D v‖²`. -/
theorem re_star_dotProduct_mulVec_ge_of_inv {D : Matrix m m ℂ} (hD : IsUnit D.det) {c : ℝ}
    (h : ∀ w, c * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (D⁻¹ *ᵥ w)).re) (v : m → ℂ) :
    c * (star (D *ᵥ v) ⬝ᵥ (D *ᵥ v)).re ≤ (star v ⬝ᵥ (D *ᵥ v)).re := by
  have h1 := h (D *ᵥ v)
  rw [re_star_dotProduct_nonsing_inv_mulVec hD, mulVec_mulVec, nonsing_inv_mul D hD,
    one_mulVec] at h1
  exact h1

omit [DecidableEq m] [DecidableEq n] in
/-- `‖M v‖² = ⟨v, Mᴴ M v⟩`. -/
theorem star_mulVec_dotProduct_mulVec (M : Matrix m n ℂ) (v : n → ℂ) :
    star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

open scoped ComplexOrder in
omit [DecidableEq m] [DecidableEq n] in
theorem re_star_dotProduct_self_nonneg (v : n → ℂ) : 0 ≤ (star v ⬝ᵥ v).re :=
  (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg v)).1

omit [DecidableEq m] in
/-- **A strictly accretive matrix is invertible**: `Re ⟨v, A v⟩ ≥ c ‖v‖²` with `c > 0` gives
`A v = 0 → v = 0`. -/
theorem isUnit_det_of_mul_re_le {A : Matrix n n ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ v, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (A *ᵥ v)).re) : IsUnit A.det := by
  refine isUnit_iff_ne_zero.2 fun hA ↦ ?_
  obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.2 hA
  have h1 := h v
  rw [hAv, dotProduct_zero, Complex.zero_re] at h1
  have h0 : (star v ⬝ᵥ v).re = 0 :=
    le_antisymm (by nlinarith [re_star_dotProduct_self_nonneg v]) (re_star_dotProduct_self_nonneg v)
  have hre : (star v ⬝ᵥ v).re = ∑ i, Complex.normSq (v i) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hre] at h0
  apply hv
  funext i
  exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    Complex.normSq_nonneg (v j)).1 h0 i (Finset.mem_univ i))

/-- **The `γ₅`-symmetric resolvent identity** ([NL1, prop:rg-step-real-inverses]): for `Γ`
Hermitian with `Γ² = 1` and `Kᴴ = Γ K Γ`, `(K + i y Γ)ᴴ (K + i y Γ) = Kᴴ K + y²`. -/
theorem conjTranspose_add_smul_mul_add_smul {K Γ : Matrix n n ℂ} (hΓ : Γᴴ = Γ)
    (hΓ2 : Γ * Γ = 1) (hK : Kᴴ = Γ * K * Γ) (y : ℝ) :
    (K + ((y : ℂ) * Complex.I) • Γ)ᴴ * (K + ((y : ℂ) * Complex.I) • Γ) =
      Kᴴ * K + ((y : ℂ) ^ 2) • 1 := by
  have hKΓ : Kᴴ * Γ = Γ * K := by rw [hK, Matrix.mul_assoc, hΓ2, Matrix.mul_one]
  rw [conjTranspose_add, conjTranspose_smul, hΓ]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hKΓ,
    hΓ2, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  have h : (y : ℂ) * Complex.I * ((y : ℂ) * -Complex.I) = (y : ℂ) ^ 2 := by
    linear_combination (-(y : ℂ) ^ 2) * Complex.I_sq
  have h2 : (y : ℂ) * -Complex.I = -((y : ℂ) * Complex.I) := by ring
  rw [smul_add, smul_smul, h, h2, neg_smul]
  abel

/-- **The resolvent bound** ([NL1, eq:rg-step-real-resolvent]): `‖(K + i y Γ) v‖² ≥ y² ‖v‖²`. -/
theorem sq_mul_re_le_re_star_mulVec_add_smul {K Γ : Matrix n n ℂ} (hΓ : Γᴴ = Γ)
    (hΓ2 : Γ * Γ = 1) (hK : Kᴴ = Γ * K * Γ) (y : ℝ) (v : n → ℂ) :
    y ^ 2 * (star v ⬝ᵥ v).re ≤ (star ((K + ((y : ℂ) * Complex.I) • Γ) *ᵥ v) ⬝ᵥ
      ((K + ((y : ℂ) * Complex.I) • Γ) *ᵥ v)).re := by
  have hK2 := star_mulVec_dotProduct_mulVec K v
  rw [star_mulVec_dotProduct_mulVec, conjTranspose_add_smul_mul_add_smul hΓ hΓ2 hK, add_mulVec,
    dotProduct_add, Complex.add_re, ← hK2, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  linarith [re_star_dotProduct_self_nonneg (K *ᵥ v)]

open scoped ComplexOrder in
/-- **`K + i y Γ` is invertible for `y ≠ 0`**, with `‖(K + i y Γ)⁻¹ w‖ ≤ |y|⁻¹ ‖w‖`
([NL1, eq:rg-step-real-resolvent]). -/
theorem isUnit_det_add_smul {K Γ : Matrix n n ℂ} (hΓ : Γᴴ = Γ) (hΓ2 : Γ * Γ = 1)
    (hK : Kᴴ = Γ * K * Γ) {y : ℝ} (hy : y ≠ 0) :
    IsUnit (K + ((y : ℂ) * Complex.I) • Γ).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 h0
  have h1 := sq_mul_re_le_re_star_mulVec_add_smul hΓ hΓ2 hK y v
  rw [hMv, dotProduct_zero, Complex.zero_re] at h1
  have h2 : 0 < (star v ⬝ᵥ v).re := by
    have h3 := re_star_dotProduct_self_nonneg v
    refine lt_of_le_of_ne h3 fun h4 ↦ hv ?_
    refine dotProduct_star_self_eq_zero.1 (Complex.ext ?_ ?_)
    · rw [Complex.zero_re]
      exact h4.symm
    · rw [Complex.zero_im]
      simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      exact Finset.sum_eq_zero fun i _ ↦ by ring
  nlinarith [sq_pos_of_ne_zero hy]

theorem sq_mul_re_le_re_inv {K Γ : Matrix n n ℂ} (hΓ : Γᴴ = Γ) (hΓ2 : Γ * Γ = 1)
    (hK : Kᴴ = Γ * K * Γ) {y : ℝ} (hy : y ≠ 0) (w : n → ℂ) :
    y ^ 2 * (star ((K + ((y : ℂ) * Complex.I) • Γ)⁻¹ *ᵥ w) ⬝ᵥ
      ((K + ((y : ℂ) * Complex.I) • Γ)⁻¹ *ᵥ w)).re ≤ (star w ⬝ᵥ w).re := by
  have h := sq_mul_re_le_re_star_mulVec_add_smul hΓ hΓ2 hK y
    ((K + ((y : ℂ) * Complex.I) • Γ)⁻¹ *ᵥ w)
  rwa [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_add_smul hΓ hΓ2 hK hy), one_mulVec] at h

/-- **The recovery identity** ([RN1, thm:reconstruction (iv)]): for `Q Q♯ = 1`,
`F = D + μ + b Q♯ Q` invertible and `b ≠ 0`, the reconstruction `T = Q (b⁻¹ D + 1 + μ/b)` and
`H = b F⁻¹ Q♯` satisfy `T H = 1`. -/
theorem recovery_mul_eq_one {D : Matrix n n ℂ} {Q : Matrix m n ℂ} {Q' : Matrix n m ℂ}
    {b μ : ℂ} (hb : b ≠ 0) (hQQ : Q * Q' = 1)
    (hF : IsUnit (D + μ • (1 : Matrix n n ℂ) + b • (Q' * Q)).det) :
    (Q * (b⁻¹ • D + (1 + μ / b) • (1 : Matrix n n ℂ))) *
      (b • ((D + μ • (1 : Matrix n n ℂ) + b • (Q' * Q))⁻¹ * Q')) = 1 := by
  set F := D + μ • (1 : Matrix n n ℂ) + b • (Q' * Q)
  have hQ : Q * Q' * Q = Q := by rw [hQQ, Matrix.one_mul]
  have h1 : b • (Q * (b⁻¹ • D + (1 + μ / b) • (1 : Matrix n n ℂ))) = Q * F := by
    simp only [F, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul,
      ← Matrix.mul_assoc, hQ, mul_inv_cancel₀ hb, one_smul]
    rw [show b * (1 + μ / b) = b + μ by field_simp, add_smul]
    abel
  rw [Matrix.mul_smul, ← Matrix.smul_mul, h1, Matrix.mul_assoc, ← Matrix.mul_assoc F,
    mul_nonsing_inv F hF, Matrix.one_mul, hQQ]

end Matrix
