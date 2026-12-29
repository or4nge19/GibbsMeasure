/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Coercive
public import GibbsMeasure.Mathlib.Analysis.Matrix.DetResolvent
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.SchurCoercivity
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The Schur complement of the penalty block matrix and its harmonic coercivity

Let `A : Matrix ι ι 𝕜` (`𝕜 = ℝ` or `ℂ`), `Q : Matrix κ ι 𝕜` and `b` real. The **penalty Schur
complement**

  `D = b - b² Q (A + b QᴴQ)⁻¹ Qᴴ`  (`Matrix.penaltySchur`)

is the Schur complement of the block `F = A + b QᴴQ` in the penalty block matrix
`fromBlocks F B Bᴴ b`, `B = -(b Qᴴ)` (`Matrix.penaltySchur_eq_sub_conjTranspose_mul_inv_mul`),
the matrix of the energy `⟨ψ, A ψ⟩ + b ‖v - Q ψ‖²` on the pairs `(ψ, v)`
(`Matrix.star_dotProduct_fromBlocks_penalty_mulVec`). For a fine operator `A` and a block average
`Q` from the fine to the coarse fields it is the coarse operator of a Gaussian block-spin step
(J. Dimock, Rev. Math. Phys. 25 (2013), 1330010, §2.2, (46)–(54):
`Δ_k = a_k - a_k² Q_k G_k Q_kᵀ`). For Hermitian `A` with nonnegative form, `b ≥ 0` and invertible
`F = A + b QᴴQ`, `Re ⟨v, D v⟩` is the minimum over the fine fields `ψ` of the fine-plus-penalty
energy `Re ⟨ψ, A ψ⟩ + b ‖v - Q ψ‖²`; this file proves that minimum, while its usual convergent
Gaussian interpretation (the integral of `exp (-⟨ψ, A ψ⟩ - b ‖v - Q ψ‖²)` over `ψ`) additionally
involves a factor independent of `v`. Without the Hermitian hypothesis `D` need not give that
minimum, even for an accretive `A` and an invertible `F`
(`Matrix.exists_not_isLeast_dotProduct_penaltySchur_mulVec`). With `⟨u, w⟩ = star u ⬝ᵥ w` and
`‖u‖² = Re ⟨u, u⟩`:

* `Matrix.isUnit_add_smul_conjTranspose_mul`: for `μ ‖x‖² ≤ Re ⟨x, A x⟩`, `μ > 0`, and `b ≥ 0`
  the penalized operator `F = A + b QᴴQ` is invertible;
* `Matrix.penaltySchur_mulVec_of_mulVec_eq`: if `F` is invertible and `F ψ = b Qᴴ v` (the
  block equation, Dimock (48)), then `D v = b (v - Q ψ)`;
* `Matrix.re_star_dotProduct_penaltySchur_mulVec_of_mulVec_eq`: if `F` is invertible and
  `F ψ = b Qᴴ v`, the energy identity `Re ⟨v, D v⟩ = b ‖v - Q ψ‖² + Re ⟨ψ, A ψ⟩`;
* `Matrix.PosSemidef.isLeast_star_vecMul_fromBlocks_dotProduct`: **the Schur complement is a
  least value** — for `A ≥ 0` invertible, `yᴴ (D - Bᴴ A⁻¹ B) y` is the least value of the block
  form of `fromBlocks A B Bᴴ D` over the first block (from Mathlib's `schur_complement_eq₁₁`);
* `Matrix.isLeast_re_star_dotProduct_penaltySchur_mulVec`: **the effective form**, its corollary
  at the penalty block matrix — for `A` Hermitian with nonnegative form, `b ≥ 0` and `F`
  invertible, `Re ⟨v, D v⟩` is the least value of `Re ⟨ψ, A ψ⟩ + b ‖v - Q ψ‖²` over the fine
  fields (Dimock (51), (54));
* `Matrix.PosSemidef.penaltySchur`: for `A ≥ 0` and `b ≥ 0`, `D ≥ 0` (Mathlib's
  `Matrix.PosDef.fromBlocks₁₁` at the penalty block matrix), also when `F` is singular;
  `Matrix.exists_not_isLeast_dotProduct_penaltySchur_mulVec`: not without the Hermitian
  hypothesis;
* `Matrix.inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec`: **harmonic
  coercivity** — for a `μ`-accretive `A` (not necessarily Hermitian), `μ > 0`, a block average
  with `‖Q x‖² ≤ c ‖x‖²` and `b > 0`, `(b⁻¹ + c μ⁻¹)⁻¹ ‖v‖² ≤ Re ⟨v, D v⟩`; it is the Hilbert
  statement `ContinuousLinearMap.inv_add_mul_inv_mul_norm_sq_le_re_inner_schur_residual` read on
  matrices;
* `Matrix.re_star_dotProduct_penaltySchur_mulVec_le`: for accretive `A` and `b ≥ 0`,
  `Re ⟨v, D v⟩ ≤ b ‖v‖²`, also when `F` is singular;
* `Matrix.penaltySchur_smul_one`: **the constant is attained** — for `b, μ > 0`, `c ≥ 0`,
  `A = μ` and `Q Qᴴ = c`, `D = (b⁻¹ + c μ⁻¹)⁻¹`;
* `Matrix.re_star_dotProduct_mulVec_le_of_mul_conjTranspose_eq`: `c ≥ 0` and `K Kᴴ = c` give
  `‖K x‖² ≤ c ‖x‖²`;
* **the fibre**: for fields with values in `𝕜^s` (`ι × s → 𝕜`; every finite-dimensional real or
  complex inner-product space in an orthonormal basis, a Lie algebra among them), a scalar kernel
  `K` acts by `K ⊗ₖ 1`; it keeps the contraction constant
  (`Matrix.re_star_dotProduct_kronecker_one_mulVec_le`) and the normalisation
  (`Matrix.kronecker_one_mul_conjTranspose_kronecker_one`);
* `Matrix.sub_smul_mul_inv_mul_smul_conjTranspose_eq_penaltySchur`: for a reverse map
  `c Qᴴ`, `c ≠ 0`, the operator `b - b² Q (R + b (c Qᴴ) Q)⁻¹ (c Qᴴ)` is
  `penaltySchur (c⁻¹ R) Q b`; if moreover `c, b, μ > 0` are real, `R` is `μ`-accretive and
  `Q (c Qᴴ) = 1`, then `c⁻¹ R` is `c⁻¹ μ`-accretive and `‖Q x‖² ≤ c⁻¹ ‖x‖²`, so the harmonic
  coercivity gives the coefficient `(b⁻¹ + c⁻¹ (c⁻¹ μ)⁻¹)⁻¹ = (b⁻¹ + μ⁻¹)⁻¹`;
* `Matrix.penaltySchur_sq_mul`, `Matrix.penaltySchur_ofReal_smul`: **the scaling in the
  average** — for real `t`, `penaltySchur A Q (t² b) = t² penaltySchur A (t Q) b`.

The average enters only through `c`: for the block mean on `L^d` sites, `Q Qᴴ = L^{-d}`.

PROVISIONAL until it lands: the definition `Matrix.penaltySchur` (reviewed; the documentation
of this file corrected accordingly).
-/

@[expose] public section

noncomputable section

open Finset RCLike
open scoped Kronecker InnerProductSpace

namespace Matrix

variable {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜]

/-- **The penalty Schur complement** `b - b² Q (A + b QᴴQ)⁻¹ Qᴴ`, the Schur complement of the block
`A + b QᴴQ` in the penalty block matrix (`penaltySchur_eq_sub_conjTranspose_mul_inv_mul`); for a
fine operator `A` and a block average `Q` it is the coarse operator of a Gaussian block-spin step.
Its effective-form minimum is characterised by
`isLeast_re_star_dotProduct_penaltySchur_mulVec` under that theorem's Hermitian,
nonnegativity and invertibility hypotheses (and not without the Hermitian one,
`exists_not_isLeast_dotProduct_penaltySchur_mulVec`). The inverse is the nonsingular inverse
(`0` at a singular matrix). -/
def penaltySchur [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι 𝕜) (Q : Matrix κ ι 𝕜)
    (b : ℝ) : Matrix κ κ 𝕜 :=
  (b : 𝕜) • 1 - (b : 𝕜) ^ 2 • (Q * (A + (b : 𝕜) • (Qᴴ * Q))⁻¹ * Qᴴ)

/-- The quadratic form of the penalized operator: `Re ⟨x, F x⟩ = Re ⟨x, A x⟩ + b ‖Q x‖²`. -/
theorem re_star_dotProduct_add_smul_conjTranspose_mul_mulVec (A : Matrix ι ι 𝕜)
    (Q : Matrix κ ι 𝕜) (b : ℝ) (x : ι → 𝕜) :
    re (star x ⬝ᵥ ((A + (b : 𝕜) • (Qᴴ * Q)) *ᵥ x)) =
      re (star x ⬝ᵥ (A *ᵥ x)) + b * re (star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)) := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, ← mulVec_mulVec, dotProduct_smul,
    star_dotProduct_conjTranspose_mulVec, map_add, smul_eq_mul, re_ofReal_mul]

/-- **The penalized operator is invertible**: for `μ ‖x‖² ≤ Re ⟨x, A x⟩`, `μ > 0`, and `b ≥ 0`,
`A + b QᴴQ` is a unit. -/
theorem isUnit_add_smul_conjTranspose_mul [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (Q : Matrix κ ι 𝕜) {b μ : ℝ} (hb : 0 ≤ b) (hμ : 0 < μ)
    (hA : ∀ x, μ * re (star x ⬝ᵥ x) ≤ re (star x ⬝ᵥ (A *ᵥ x))) :
    IsUnit (A + (b : 𝕜) • (Qᴴ * Q)) :=
  isUnit_of_mul_re_dotProduct_le hμ fun x ↦ by
    rw [re_star_dotProduct_add_smul_conjTranspose_mul_mulVec]
    have h1 := hA x
    have h2 := mul_nonneg hb (re_star_dotProduct_nonneg (Q *ᵥ x))
    linarith

/-- **The coarse operator from the block equation**: if `(A + b QᴴQ) ψ = b Qᴴ v` and the
penalized operator is invertible, then `D v = b (v - Q ψ)`. -/
theorem penaltySchur_mulVec_of_mulVec_eq [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι 𝕜} {Q : Matrix κ ι 𝕜} {b : ℝ} (hF : IsUnit (A + (b : 𝕜) • (Qᴴ * Q)))
    {v : κ → 𝕜} {ψ : ι → 𝕜} (hψ : (A + (b : 𝕜) • (Qᴴ * Q)) *ᵥ ψ = (b : 𝕜) • (Qᴴ *ᵥ v)) :
    penaltySchur A Q b *ᵥ v = (b : 𝕜) • (v - Q *ᵥ ψ) := by
  have hψ' : ψ = (A + (b : 𝕜) • (Qᴴ * Q))⁻¹ *ᵥ ((b : 𝕜) • (Qᴴ *ᵥ v)) := by
    rw [← hψ, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hF), one_mulVec]
  rw [hψ']
  simp only [penaltySchur, sub_mulVec, smul_mulVec, one_mulVec, mulVec_smul,
    ← mulVec_mulVec, smul_sub, smul_smul, sq]

/-- **The energy identity**: if `(A + b QᴴQ) ψ = b Qᴴ v` and the penalized operator is
invertible, then `Re ⟨v, D v⟩ = b ‖v - Q ψ‖² + Re ⟨ψ, A ψ⟩`. -/
theorem re_star_dotProduct_penaltySchur_mulVec_of_mulVec_eq [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι 𝕜} {Q : Matrix κ ι 𝕜} {b : ℝ} (hF : IsUnit (A + (b : 𝕜) • (Qᴴ * Q)))
    {v : κ → 𝕜} {ψ : ι → 𝕜} (hψ : (A + (b : 𝕜) • (Qᴴ * Q)) *ᵥ ψ = (b : 𝕜) • (Qᴴ *ᵥ v)) :
    re (star v ⬝ᵥ (penaltySchur A Q b *ᵥ v)) =
      b * re (star (v - Q *ᵥ ψ) ⬝ᵥ (v - Q *ᵥ ψ)) + re (star ψ ⬝ᵥ (A *ᵥ ψ)) := by
  rw [penaltySchur_mulVec_of_mulVec_eq hF hψ]
  have hres : (b : 𝕜) • (Qᴴ *ᵥ (v - Q *ᵥ ψ)) = A *ᵥ ψ := by
    rw [mulVec_sub, smul_sub, ← hψ, add_mulVec, smul_mulVec, ← mulVec_mulVec,
      add_sub_cancel_right]
  calc re (star v ⬝ᵥ ((b : 𝕜) • (v - Q *ᵥ ψ)))
      = re (star ((v - Q *ᵥ ψ) + Q *ᵥ ψ) ⬝ᵥ ((b : 𝕜) • (v - Q *ᵥ ψ))) := by
        rw [sub_add_cancel]
    _ = _ := by
      rw [star_add, add_dotProduct, ← star_dotProduct_conjTranspose_mulVec, mulVec_smul, hres,
        dotProduct_smul, smul_eq_mul, map_add, re_ofReal_mul]

/-- **The quadratic form of the coarse operator**:
`⟨v, D v⟩ = b ⟨v, v⟩ - b² ⟨Qᴴ v, (A + b QᴴQ)⁻¹ Qᴴ v⟩`, with no hypothesis. -/
theorem star_dotProduct_penaltySchur_mulVec [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι 𝕜) (Q : Matrix κ ι 𝕜) (b : ℝ) (v : κ → 𝕜) :
    star v ⬝ᵥ (penaltySchur A Q b *ᵥ v) = (b : 𝕜) * (star v ⬝ᵥ v) -
      (b : 𝕜) ^ 2 * (star (Qᴴ *ᵥ v) ⬝ᵥ ((A + (b : 𝕜) • (Qᴴ * Q))⁻¹ *ᵥ (Qᴴ *ᵥ v))) := by
  have hQv : star v ᵥ* Q = star (Qᴴ *ᵥ v) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [penaltySchur, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec (star v) Q, hQv, smul_eq_mul, smul_eq_mul]

/-- **The upper bound** `Re ⟨v, D v⟩ ≤ b ‖v‖²` for an accretive fine operator and `b ≥ 0`. -/
theorem re_star_dotProduct_penaltySchur_mulVec_le [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι 𝕜} (Q : Matrix κ ι 𝕜) {b : ℝ} (hb : 0 ≤ b)
    (hA : ∀ x, 0 ≤ re (star x ⬝ᵥ (A *ᵥ x))) (v : κ → 𝕜) :
    re (star v ⬝ᵥ (penaltySchur A Q b *ᵥ v)) ≤ b * re (star v ⬝ᵥ v) := by
  set F := A + (b : 𝕜) • (Qᴴ * Q) with hFdef
  have hFpos : ∀ x, 0 ≤ re (star x ⬝ᵥ (F *ᵥ x)) := fun x ↦ by
    rw [hFdef, re_star_dotProduct_add_smul_conjTranspose_mul_mulVec]
    have h1 := hA x
    have h2 := mul_nonneg hb (re_star_dotProduct_nonneg (Q *ᵥ x))
    linarith
  have hinv : 0 ≤ re (star (Qᴴ *ᵥ v) ⬝ᵥ (F⁻¹ *ᵥ (Qᴴ *ᵥ v))) := by
    by_cases hF : IsUnit F.det
    · have hFy : F *ᵥ (F⁻¹ *ᵥ (Qᴴ *ᵥ v)) = Qᴴ *ᵥ v := by
        rw [mulVec_mulVec, mul_nonsing_inv _ hF, one_mulVec]
      have h := hFpos (F⁻¹ *ᵥ (Qᴴ *ᵥ v))
      rw [star_dotProduct, RCLike.star_def, conj_re] at h
      rwa [hFy] at h
    · rw [nonsing_inv_apply_not_isUnit _ hF, zero_mulVec, dotProduct_zero, map_zero]
  rw [star_dotProduct_penaltySchur_mulVec, ← hFdef, map_sub, re_ofReal_mul,
    ← ofReal_pow, re_ofReal_mul]
  nlinarith [sq_nonneg b]

section SchurMinimum

variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] [PartialOrder R] [StarRing R]
  [StarOrderedRing R]

/-- **The Schur complement is the least value of a block form over the first block**: for a
positive semidefinite invertible `A`, the least value of
`x ↦ (x ⊕ y)ᴴ (fromBlocks A B Bᴴ D) (x ⊕ y)` is `yᴴ (D - Bᴴ A⁻¹ B) y`, attained at
`x = -A⁻¹ B y` (Mathlib's completion of the square `Matrix.schur_complement_eq₁₁`). -/
theorem PosSemidef.isLeast_star_vecMul_fromBlocks_dotProduct [DecidableEq m]
    {A : Matrix m m R} (hA : A.PosSemidef) [Invertible A] (B : Matrix m n R)
    (D : Matrix n n R) (y : n → R) :
    IsLeast (Set.range fun x ↦ star (Sum.elim x y) ᵥ* fromBlocks A B Bᴴ D ⬝ᵥ Sum.elim x y)
      (star y ᵥ* (D - Bᴴ * A⁻¹ * B) ⬝ᵥ y) := by
  refine ⟨⟨-((A⁻¹ * B) *ᵥ y), ?_⟩, ?_⟩
  · dsimp only
    rw [schur_complement_eq₁₁ B D _ _ hA.isHermitian, neg_add_cancel, dotProduct_zero,
      zero_add]
  · rintro _ ⟨x, rfl⟩
    dsimp only
    rw [schur_complement_eq₁₁ B D _ _ hA.isHermitian]
    have h := hA.dotProduct_mulVec_nonneg (x + (A⁻¹ * B) *ᵥ y)
    rw [dotProduct_mulVec] at h
    exact le_add_of_nonneg_left h

end SchurMinimum

/-- **The penalty Schur complement is a Schur complement**: with `F = A + b QᴴQ` and
`B = -(b Qᴴ)`, `penaltySchur A Q b = b - Bᴴ F⁻¹ B`, the Schur complement of the block `F` in the
penalty block matrix `fromBlocks F B Bᴴ b`. -/
theorem penaltySchur_eq_sub_conjTranspose_mul_inv_mul [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι 𝕜) (Q : Matrix κ ι 𝕜) (b : ℝ) :
    penaltySchur A Q b = (b : 𝕜) • 1 -
      (-((b : 𝕜) • Qᴴ))ᴴ * (A + (b : 𝕜) • (Qᴴ * Q))⁻¹ * (-((b : 𝕜) • Qᴴ)) := by
  simp only [penaltySchur, conjTranspose_neg, conjTranspose_smul, conjTranspose_conjTranspose,
    RCLike.star_def, RCLike.conj_ofReal, Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

/-- **The penalty block matrix is the matrix of the fine-plus-penalty energy**: with
`F = A + b QᴴQ` and `B = -(b Qᴴ)`,
`(x ⊕ y)ᴴ (fromBlocks F B Bᴴ b) (x ⊕ y) = ⟨x, A x⟩ + b ‖y - Q x‖²`. -/
theorem star_dotProduct_fromBlocks_penalty_mulVec [DecidableEq κ] (A : Matrix ι ι 𝕜)
    (Q : Matrix κ ι 𝕜) (b : ℝ) (x : ι → 𝕜) (y : κ → 𝕜) :
    star (Sum.elim x y) ⬝ᵥ (fromBlocks (A + (b : 𝕜) • (Qᴴ * Q)) (-((b : 𝕜) • Qᴴ))
        (-((b : 𝕜) • Qᴴ))ᴴ ((b : 𝕜) • 1) *ᵥ Sum.elim x y) =
      star x ⬝ᵥ (A *ᵥ x) + (b : 𝕜) * (star (y - Q *ᵥ x) ⬝ᵥ (y - Q *ᵥ x)) := by
  rw [fromBlocks_mulVec, Function.star_sumElim, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, conjTranspose_neg, conjTranspose_smul,
    conjTranspose_conjTranspose, RCLike.star_def, RCLike.conj_ofReal, add_mulVec, neg_mulVec,
    smul_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_neg, dotProduct_smul,
    smul_eq_mul, star_dotProduct_conjTranspose_mulVec, star_sub, sub_dotProduct, dotProduct_sub]
  ring

section Order

open scoped ComplexOrder

/-- **The effective form** (Dimock (51), (54)), the least value of the penalty block form
(`Matrix.PosSemidef.isLeast_star_vecMul_fromBlocks_dotProduct` at the penalty block matrix): for
`A` Hermitian with nonnegative form, `b ≥ 0` and `A + b QᴴQ` invertible, `Re ⟨v, D v⟩` is the
least value of `ψ ↦ Re ⟨ψ, A ψ⟩ + b ‖v - Q ψ‖²`. -/
theorem isLeast_re_star_dotProduct_penaltySchur_mulVec [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι 𝕜} {Q : Matrix κ ι 𝕜} {b : ℝ} (hb : 0 ≤ b) (hH : A.IsHermitian)
    (hA : ∀ x, 0 ≤ re (star x ⬝ᵥ (A *ᵥ x))) (hF : IsUnit (A + (b : 𝕜) • (Qᴴ * Q)))
    (v : κ → 𝕜) :
    IsLeast (Set.range fun ψ ↦ re (star ψ ⬝ᵥ (A *ᵥ ψ)) +
        b * re (star (v - Q *ᵥ ψ) ⬝ᵥ (v - Q *ᵥ ψ)))
      (re (star v ⬝ᵥ (penaltySchur A Q b *ᵥ v))) := by
  have hApsd : A.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦
    RCLike.nonneg_iff.2 ⟨hA x, hH.im_star_dotProduct_mulVec_self x⟩
  have hb' : (0 : 𝕜) ≤ b := RCLike.ofReal_nonneg.2 hb
  have hFpsd : (A + (b : 𝕜) • (Qᴴ * Q)).PosSemidef :=
    hApsd.add ((posSemidef_conjTranspose_mul_self Q).smul hb')
  have _ : Invertible (A + (b : 𝕜) • (Qᴴ * Q)) := hF.invertible
  have hform : ∀ ψ, star (Sum.elim ψ v) ᵥ* fromBlocks (A + (b : 𝕜) • (Qᴴ * Q))
      (-((b : 𝕜) • Qᴴ)) (-((b : 𝕜) • Qᴴ))ᴴ ((b : 𝕜) • 1) ⬝ᵥ Sum.elim ψ v =
      star ψ ⬝ᵥ (A *ᵥ ψ) + (b : 𝕜) * (star (v - Q *ᵥ ψ) ⬝ᵥ (v - Q *ᵥ ψ)) := fun ψ ↦ by
    rw [← dotProduct_mulVec]
    exact star_dotProduct_fromBlocks_penalty_mulVec A Q b ψ v
  have hmin : star v ᵥ* ((b : 𝕜) • 1 - (-((b : 𝕜) • Qᴴ))ᴴ * (A + (b : 𝕜) • (Qᴴ * Q))⁻¹ *
      (-((b : 𝕜) • Qᴴ))) ⬝ᵥ v = star v ⬝ᵥ (penaltySchur A Q b *ᵥ v) := by
    rw [← penaltySchur_eq_sub_conjTranspose_mul_inv_mul, dotProduct_mulVec]
  have hre : ∀ ψ, re (star ψ ⬝ᵥ (A *ᵥ ψ) + (b : 𝕜) * (star (v - Q *ᵥ ψ) ⬝ᵥ (v - Q *ᵥ ψ))) =
      re (star ψ ⬝ᵥ (A *ᵥ ψ)) + b * re (star (v - Q *ᵥ ψ) ⬝ᵥ (v - Q *ᵥ ψ)) := fun ψ ↦ by
    rw [map_add, re_ofReal_mul]
  obtain ⟨⟨ψ, hψ⟩, hlow⟩ :=
    hFpsd.isLeast_star_vecMul_fromBlocks_dotProduct (-((b : 𝕜) • Qᴴ)) ((b : 𝕜) • 1) v
  refine ⟨⟨ψ, ?_⟩, ?_⟩
  · dsimp only at hψ ⊢
    rw [← hre, ← hform, hψ, hmin]
  · rintro _ ⟨x, rfl⟩
    have h := hlow ⟨x, rfl⟩
    dsimp only at h ⊢
    rw [hform, hmin] at h
    rw [← hre]
    exact (RCLike.le_iff_re_im.1 h).1

/-- **The penalty Schur complement of a positive semidefinite matrix is positive semidefinite**:
for `A ≥ 0` and `b ≥ 0`, `penaltySchur A Q b ≥ 0`. When `A + b QᴴQ` is invertible it is
positive definite and this is Mathlib's `Matrix.PosDef.fromBlocks₁₁` at the penalty block
matrix, which is positive semidefinite as the matrix of the energy `⟨ψ, A ψ⟩ + b ‖v - Q ψ‖²`
(`star_dotProduct_fromBlocks_penalty_mulVec`); when it is singular the complement is `b`. -/
theorem PosSemidef.penaltySchur [DecidableEq ι] [DecidableEq κ] {A : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (Q : Matrix κ ι 𝕜) {b : ℝ} (hb : 0 ≤ b) :
    (Matrix.penaltySchur A Q b).PosSemidef := by
  have hb' : (0 : 𝕜) ≤ b := RCLike.ofReal_nonneg.2 hb
  have hF : (A + (b : 𝕜) • (Qᴴ * Q)).PosSemidef :=
    hA.add ((posSemidef_conjTranspose_mul_self Q).smul hb')
  by_cases hu : IsUnit (A + (b : 𝕜) • (Qᴴ * Q))
  · have _ : Invertible (A + (b : 𝕜) • (Qᴴ * Q)) := hu.invertible
    rw [Matrix.penaltySchur_eq_sub_conjTranspose_mul_inv_mul]
    refine (PosDef.fromBlocks₁₁ _ _ (hF.posDef_iff_isUnit.2 hu)).1 ?_
    refine PosSemidef.of_dotProduct_mulVec_nonneg (IsHermitian.fromBlocks hF.isHermitian rfl
      (PosSemidef.one.smul hb').isHermitian) fun z ↦ ?_
    rw [← Sum.elim_comp_inl_inr z, star_dotProduct_fromBlocks_penalty_mulVec]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _)
      (mul_nonneg hb' (dotProduct_star_self_nonneg _))
  · have h0 : (A + (b : 𝕜) • (Qᴴ * Q))⁻¹ = 0 :=
      nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).2 hu)
    rw [Matrix.penaltySchur, h0, Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero]
    exact PosSemidef.one.smul hb'

end Order

/-- **Harmonic coercivity of the coarse operator**: for a fine operator with
`μ ‖x‖² ≤ Re ⟨x, A x⟩` (not necessarily Hermitian), `μ > 0`, a block average with
`‖Q x‖² ≤ c ‖x‖²`, `c ≥ 0`, and a penalty `b > 0`, `(b⁻¹ + c μ⁻¹)⁻¹ ‖v‖² ≤ Re ⟨v, D v⟩` for
every coarse field `v`. The fine field is the solution of the block equation, which exists
since the penalized operator is invertible. -/
theorem inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec [DecidableEq ι]
    [DecidableEq κ] {A : Matrix ι ι 𝕜} {Q : Matrix κ ι 𝕜} {b μ c : ℝ} (hb : 0 < b)
    (hμ : 0 < μ) (hc : 0 ≤ c) (hA : ∀ x, μ * re (star x ⬝ᵥ x) ≤ re (star x ⬝ᵥ (A *ᵥ x)))
    (hQ : ∀ x, re (star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)) ≤ c * re (star x ⬝ᵥ x)) (v : κ → 𝕜) :
    (b⁻¹ + c * μ⁻¹)⁻¹ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (penaltySchur A Q b *ᵥ v)) := by
  have hF := isUnit_add_smul_conjTranspose_mul Q hb.le hμ hA
  set ψ := (A + (b : 𝕜) • (Qᴴ * Q))⁻¹ *ᵥ ((b : 𝕜) • (Qᴴ *ᵥ v)) with hψdef
  have hψ : (A + (b : 𝕜) • (Qᴴ * Q)) *ᵥ ψ = (b : 𝕜) • (Qᴴ *ᵥ v) := by
    rw [hψdef, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hF), one_mulVec]
  clear_value ψ
  rw [penaltySchur_mulVec_of_mulVec_eq hF hψ]
  have hblock : A *ᵥ ψ + (b : 𝕜) • (Qᴴ *ᵥ (Q *ᵥ ψ)) = (b : 𝕜) • (Qᴴ *ᵥ v) := by
    rw [← hψ, add_mulVec, smul_mulVec, mulVec_mulVec]
  let A' := (toEuclideanLin A).toContinuousLinearMap
  let S := (toEuclideanLin Q).toContinuousLinearMap
  have hadj (u : κ → 𝕜) : S.adjoint (WithLp.toLp 2 u) = WithLp.toLp 2 (Qᴴ *ᵥ u) := by
    change (toEuclideanLin Q).toContinuousLinearMap.adjoint _ = _
    rw [← LinearMap.adjoint_toContinuousLinearMap, ← toEuclideanLin_conjTranspose_eq_adjoint]
    rfl
  have hin (x y : ι → 𝕜) : ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_𝕜 = star x ⬝ᵥ y := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have hcoarse (x y : κ → 𝕜) : ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_𝕜 = star x ⬝ᵥ y := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have hψ' : A' (WithLp.toLp 2 ψ) + (b : 𝕜) • S.adjoint (S (WithLp.toLp 2 ψ)) =
      (b : 𝕜) • S.adjoint (WithLp.toLp 2 v) := by
    change WithLp.toLp 2 (A *ᵥ ψ) + (b : 𝕜) • S.adjoint (WithLp.toLp 2 (Q *ᵥ ψ)) = _
    rw [hadj, hadj]
    ext i
    exact congrFun hblock i
  have hA' : ∀ x, μ * ‖x‖ ^ 2 ≤ re ⟪x, A' x⟫_𝕜 := by
    rintro ⟨u⟩
    change μ * ‖WithLp.toLp 2 u‖ ^ 2 ≤ re ⟪WithLp.toLp 2 u, WithLp.toLp 2 (A *ᵥ u)⟫_𝕜
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), hin, hin]
    exact hA u
  have hS : ∀ x, ‖S x‖ ^ 2 ≤ c * ‖x‖ ^ 2 := by
    rintro ⟨u⟩
    change ‖WithLp.toLp 2 (Q *ᵥ u)‖ ^ 2 ≤ c * ‖WithLp.toLp 2 u‖ ^ 2
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜), hin, hcoarse]
    exact hQ u
  have H := ContinuousLinearMap.inv_add_mul_inv_mul_norm_sq_le_re_inner_schur_residual A' S hb
    hμ hc hA' hS (WithLp.toLp 2 v) (WithLp.toLp 2 ψ) hψ'
  change (b⁻¹ + c * μ⁻¹)⁻¹ * ‖WithLp.toLp 2 v‖ ^ 2 ≤
    re ⟪WithLp.toLp 2 v, WithLp.toLp 2 ((b : 𝕜) • (v - Q *ᵥ ψ))⟫_𝕜 at H
  rwa [← inner_self_eq_norm_sq (𝕜 := 𝕜), hcoarse, hcoarse] at H

/-- **A normalised average contracts**: `K Kᴴ = c` with `c ≥ 0` gives `‖K x‖² ≤ c ‖x‖²`. -/
theorem re_star_dotProduct_mulVec_le_of_mul_conjTranspose_eq [DecidableEq κ]
    {K : Matrix κ ι 𝕜} {c : ℝ} (hc : 0 ≤ c) (hK : K * Kᴴ = (c : 𝕜) • 1) (x : ι → 𝕜) :
    re (star (K *ᵥ x) ⬝ᵥ (K *ᵥ x)) ≤ c * re (star x ⬝ᵥ x) := by
  classical
  let S := (toEuclideanLin K).toContinuousLinearMap
  have hadj (u : κ → 𝕜) : S.adjoint (WithLp.toLp 2 u) = WithLp.toLp 2 (Kᴴ *ᵥ u) := by
    change (toEuclideanLin K).toContinuousLinearMap.adjoint _ = _
    rw [← LinearMap.adjoint_toContinuousLinearMap, ← toEuclideanLin_conjTranspose_eq_adjoint]
    rfl
  have hSS : ∀ y, S (S.adjoint y) = (c : 𝕜) • y := by
    rintro ⟨u⟩
    rw [hadj]
    change WithLp.toLp 2 (K *ᵥ (Kᴴ *ᵥ u)) = _
    rw [mulVec_mulVec, hK, smul_mulVec, one_mulVec]
    rfl
  have H := ContinuousLinearMap.norm_map_sq_le_of_apply_adjoint_apply_eq S hc hSS
    (WithLp.toLp 2 x)
  change ‖WithLp.toLp 2 (K *ᵥ x)‖ ^ 2 ≤ c * ‖WithLp.toLp 2 x‖ ^ 2 at H
  rwa [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜),
    EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm,
    dotProduct_comm x] at H

/-- **The constant is attained**: for `A = μ`, `Q Qᴴ = c`, `μ, b > 0`, `c ≥ 0`, the coarse
operator is `(b⁻¹ + c μ⁻¹)⁻¹`. -/
theorem penaltySchur_smul_one [DecidableEq ι] [DecidableEq κ] (Q : Matrix κ ι 𝕜)
    {b μ c : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hc : 0 ≤ c) (hQ : Q * Qᴴ = (c : 𝕜) • 1) :
    penaltySchur ((μ : 𝕜) • 1) Q b = (((b⁻¹ + c * μ⁻¹)⁻¹ : ℝ) : 𝕜) • 1 := by
  set F := (μ : 𝕜) • (1 : Matrix ι ι 𝕜) + (b : 𝕜) • (Qᴴ * Q) with hFdef
  have hF : IsUnit F := isUnit_add_smul_conjTranspose_mul Q hb.le hμ fun x ↦ by
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, re_ofReal_mul]
  have hden : 0 < μ + b * c := by positivity
  have hm : (μ : 𝕜) + (b : 𝕜) * (c : 𝕜) ≠ 0 := by exact_mod_cast hden.ne'
  have hQF : Q * F = ((μ : 𝕜) + (b : 𝕜) * (c : 𝕜)) • Q := by
    rw [hFdef, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      ← Matrix.mul_assoc, hQ, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← add_smul]
  have h1 : Q = ((μ : 𝕜) + (b : 𝕜) * (c : 𝕜)) • (Q * F⁻¹) := by
    rw [← Matrix.smul_mul, ← hQF, Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hF), Matrix.mul_one]
  have hQFi : Q * F⁻¹ = ((μ : 𝕜) + (b : 𝕜) * (c : 𝕜))⁻¹ • Q := by
    calc Q * F⁻¹ = (((μ : 𝕜) + (b : 𝕜) * (c : 𝕜))⁻¹ * ((μ : 𝕜) + (b : 𝕜) * (c : 𝕜))) •
          (Q * F⁻¹) := by rw [inv_mul_cancel₀ hm, one_smul]
      _ = _ := by rw [mul_smul, ← h1]
  have hreal : b - b ^ 2 * (μ + b * c)⁻¹ * c = (b⁻¹ + c * μ⁻¹)⁻¹ := by
    have hb0 : b ≠ 0 := hb.ne'
    have hμ0 : μ ≠ 0 := hμ.ne'
    have hd0 : μ + b * c ≠ 0 := hden.ne'
    have h2 : b⁻¹ + c * μ⁻¹ = (μ + b * c) / (b * μ) := by
      field_simp
    rw [h2, inv_div]
    field_simp
    ring
  rw [penaltySchur, ← hFdef, hQFi, Matrix.smul_mul, hQ, smul_smul, smul_smul, ← sub_smul]
  congr 1
  exact_mod_cast hreal

/-- **The fibre keeps the contraction**: if `‖K x‖² ≤ c ‖x‖²` for the scalar kernel `K`, then
`‖(K ⊗ₖ 1) x‖² ≤ c ‖x‖²` on fields `ι × s → 𝕜` with values in the fibre `𝕜^s`. -/
theorem re_star_dotProduct_kronecker_one_mulVec_le {s : Type*} [Fintype s] [DecidableEq s]
    {K : Matrix κ ι 𝕜} {c : ℝ} (hK : ∀ x, re (star (K *ᵥ x) ⬝ᵥ (K *ᵥ x)) ≤ c * re (star x ⬝ᵥ x))
    (x : ι × s → 𝕜) :
    re (star ((K ⊗ₖ (1 : Matrix s s 𝕜)) *ᵥ x) ⬝ᵥ ((K ⊗ₖ (1 : Matrix s s 𝕜)) *ᵥ x)) ≤
      c * re (star x ⬝ᵥ x) := by
  have happ : ∀ p : κ × s, ((K ⊗ₖ (1 : Matrix s s 𝕜)) *ᵥ x) p =
      (K *ᵥ fun i ↦ x (i, p.2)) p.1 := by
    rintro ⟨k, a⟩
    simp only [mulVec, dotProduct, kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [re_star_dotProduct_self, re_star_dotProduct_self, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_comm (f := fun i a ↦ ‖x (i, a)‖ ^ 2),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h := hK fun i ↦ x (i, a)
  rw [re_star_dotProduct_self, re_star_dotProduct_self] at h
  simpa only [happ] using h

omit [Fintype κ] in
/-- **The fibre keeps the normalisation**: `K Kᴴ = c` gives `(K ⊗ₖ 1) (K ⊗ₖ 1)ᴴ = c`. -/
theorem kronecker_one_mul_conjTranspose_kronecker_one {s : Type*} [Fintype s] [DecidableEq s]
    [DecidableEq κ] {K : Matrix κ ι 𝕜} {c : 𝕜} (hK : K * Kᴴ = c • 1) :
    (K ⊗ₖ (1 : Matrix s s 𝕜)) * (K ⊗ₖ (1 : Matrix s s 𝕜))ᴴ = c • 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hK, Matrix.one_mul,
    smul_kronecker, one_kronecker_one]

/-- **The reverse-map convention**: with the reverse map `c Qᴴ`, `c ≠ 0`, the operator
`b - b² Q (R + b (c Qᴴ) Q)⁻¹ (c Qᴴ)` is the coarse operator of `c⁻¹ R`. -/
theorem sub_smul_mul_inv_mul_smul_conjTranspose_eq_penaltySchur [DecidableEq ι]
    [DecidableEq κ] (R : Matrix ι ι 𝕜) (Q : Matrix κ ι 𝕜) (b : ℝ) {c : 𝕜} (hc : c ≠ 0) :
    (b : 𝕜) • 1 - (b : 𝕜) ^ 2 • (Q * (R + (b : 𝕜) • ((c • Qᴴ) * Q))⁻¹ * (c • Qᴴ)) =
      penaltySchur (c⁻¹ • R) Q b := by
  have hF : c⁻¹ • R + (b : 𝕜) • (Qᴴ * Q) = c⁻¹ • (R + (b : 𝕜) • ((c • Qᴴ) * Q)) := by
    rw [smul_add, Matrix.smul_mul, smul_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ hc,
      one_mul]
  rw [penaltySchur, hF, inv_smul_of_ne_zero _ (inv_ne_zero hc), inv_inv]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- **The scaling in the average**: for real `t`,
`penaltySchur A Q (t² b) = t² penaltySchur A (t Q) b`, with no hypothesis. -/
theorem penaltySchur_sq_mul [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι 𝕜)
    (Q : Matrix κ ι 𝕜) (b t : ℝ) :
    penaltySchur A Q (t ^ 2 * b) =
      ((t ^ 2 : ℝ) : 𝕜) • penaltySchur A ((t : 𝕜) • Q) b := by
  have hQ : ((t : 𝕜) • Q)ᴴ = (t : 𝕜) • Qᴴ := by
    rw [conjTranspose_smul, RCLike.star_def, conj_ofReal]
  have hF : A + (b : 𝕜) • (((t : 𝕜) • Q)ᴴ * ((t : 𝕜) • Q)) =
      A + ((t ^ 2 * b : ℝ) : 𝕜) • (Qᴴ * Q) := by
    rw [hQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    refine congrArg (fun s : 𝕜 ↦ A + s • (Qᴴ * Q)) ?_
    push_cast
    ring
  unfold penaltySchur
  rw [hF, hQ]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
  match_scalars <;> ring

/-- **The scaling in the average**, solved: for real `t ≠ 0`,
`penaltySchur A (t Q) b = t⁻² penaltySchur A Q (t² b)`. -/
theorem penaltySchur_ofReal_smul [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι 𝕜)
    (Q : Matrix κ ι 𝕜) (b : ℝ) {t : ℝ} (ht : t ≠ 0) :
    penaltySchur A ((t : 𝕜) • Q) b =
      (((t ^ 2)⁻¹ : ℝ) : 𝕜) • penaltySchur A Q (t ^ 2 * b) := by
  rw [penaltySchur_sq_mul, smul_smul, ← ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 2 ht),
    ofReal_one, one_smul]

/-- **The least value needs a Hermitian fine operator**: over `ℝ` the fine operator
`A = !![1, -1; 1, 1]` has `⟨x, A x⟩ = ‖x‖²` and `A + 1` is invertible, but at `Q = 1`, `b = 1`
and `v = (1, 0)` the form `⟨v, D v⟩ = 3 / 5` is not the least value of
`ψ ↦ ⟨ψ, A ψ⟩ + ‖v - ψ‖²` (that value is `1 / 2`, at `ψ = v / 2`). This is the conclusion of
`isLeast_re_star_dotProduct_penaltySchur_mulVec` at `𝕜 = ℝ`, refuted when its Hermitian
hypothesis is dropped and the others hold. -/
theorem exists_not_isLeast_dotProduct_penaltySchur_mulVec :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, (∀ x, x ⬝ᵥ x ≤ x ⬝ᵥ (A *ᵥ x)) ∧ IsUnit (A + 1) ∧
      ¬ IsLeast (Set.range fun ψ ↦ ψ ⬝ᵥ (A *ᵥ ψ) + (![1, 0] - ψ) ⬝ᵥ (![1, 0] - ψ))
        (![1, 0] ⬝ᵥ (penaltySchur A 1 1 *ᵥ ![1, 0])) := by
  have hF : (!![1, -1; 1, 1] + 1 : Matrix (Fin 2) (Fin 2) ℝ) *
      !![2 / 5, 1 / 5; -1 / 5, 2 / 5] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hD : penaltySchur (!![1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      1 - !![2 / 5, 1 / 5; -1 / 5, 2 / 5] := by
    simp only [penaltySchur, RCLike.ofReal_one, one_smul, one_pow, conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.inv_eq_right_inv hF]
  refine ⟨!![1, -1; 1, 1], fun x ↦ le_of_eq ?_,
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hF), ?_⟩
  · simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  · rintro ⟨-, hle⟩
    have h := hle (Set.mem_range_self (![1 / 2, 0] : Fin 2 → ℝ))
    rw [hD] at h
    norm_num [dotProduct, mulVec, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply] at h

end Matrix

/-! ### Axiom guards -/

/-- info:
'Matrix.inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec

/-- info:
'Matrix.isLeast_re_star_dotProduct_penaltySchur_mulVec' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isLeast_re_star_dotProduct_penaltySchur_mulVec

/-- info:
'Matrix.penaltySchur_smul_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchur_smul_one

/-- info:
'Matrix.exists_not_isLeast_dotProduct_penaltySchur_mulVec' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_not_isLeast_dotProduct_penaltySchur_mulVec

/-- info:
'Matrix.re_star_dotProduct_add_smul_conjTranspose_mul_mulVec' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_star_dotProduct_add_smul_conjTranspose_mul_mulVec

/-- info:
'Matrix.isUnit_add_smul_conjTranspose_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isUnit_add_smul_conjTranspose_mul

/-- info:
'Matrix.penaltySchur_mulVec_of_mulVec_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchur_mulVec_of_mulVec_eq

/-- info:
'Matrix.re_star_dotProduct_penaltySchur_mulVec_of_mulVec_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_star_dotProduct_penaltySchur_mulVec_of_mulVec_eq

/-- info:
'Matrix.star_dotProduct_penaltySchur_mulVec' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.star_dotProduct_penaltySchur_mulVec

/-- info:
'Matrix.re_star_dotProduct_penaltySchur_mulVec_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_star_dotProduct_penaltySchur_mulVec_le

/-- info:
'Matrix.re_star_dotProduct_mulVec_le_of_mul_conjTranspose_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_star_dotProduct_mulVec_le_of_mul_conjTranspose_eq

/-- info:
'Matrix.re_star_dotProduct_kronecker_one_mulVec_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_star_dotProduct_kronecker_one_mulVec_le

/-- info:
'Matrix.kronecker_one_mul_conjTranspose_kronecker_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.kronecker_one_mul_conjTranspose_kronecker_one

/-- info:
'Matrix.sub_smul_mul_inv_mul_smul_conjTranspose_eq_penaltySchur' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sub_smul_mul_inv_mul_smul_conjTranspose_eq_penaltySchur

/-- info:
'Matrix.penaltySchur_sq_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchur_sq_mul

/-- info:
'Matrix.penaltySchur_ofReal_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchur_ofReal_smul

/-- info:
'Matrix.PosSemidef.isLeast_star_vecMul_fromBlocks_dotProduct' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosSemidef.isLeast_star_vecMul_fromBlocks_dotProduct

/-- info:
'Matrix.penaltySchur_eq_sub_conjTranspose_mul_inv_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchur_eq_sub_conjTranspose_mul_inv_mul

/-- info:
'Matrix.star_dotProduct_fromBlocks_penalty_mulVec' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.star_dotProduct_fromBlocks_penalty_mulVec

/-- info:
'Matrix.PosSemidef.penaltySchur' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosSemidef.penaltySchur
