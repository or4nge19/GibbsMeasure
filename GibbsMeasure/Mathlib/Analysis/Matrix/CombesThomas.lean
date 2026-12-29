/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Coercive
public import GibbsMeasure.Mathlib.Analysis.Matrix.SchurTest
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The Combes–Thomas estimate

Let `ι` be a finite pseudometric space and `A : Matrix ι ι 𝕜` (`𝕜 = ℝ` or `ℂ`) a matrix whose
Hermitian part is at least `γ`, `(A + Aᴴ - 2γ).PosSemidef`, that is `γ ‖v‖² ≤ Re ⟨v, A v⟩` for every
`v` (`Matrix.mul_re_dotProduct_le_re_dotProduct_mulVec`); `A` need not be Hermitian. Suppose its
weighted Schur norm for the exponential weight `exp (δ d(x, y))` is at most `K`
(`Matrix.weightedSchurNorm`, `Matrix.expWeight`). For `0 ≤ ε < δ` and `t : 𝕜` with
`ε K / (δ - ε) < γ + Re t`, the matrix `A + t` is invertible and

`‖(A + t)⁻¹ x y‖ ≤ (γ + Re t - ε K / (δ - ε))⁻¹ · exp (-ε d(x, y))`

(`Matrix.norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le`). The constants do not depend on
the number of indices. Method: conjugation by the diagonal `exp (ε d(·, y))` changes `A` by a
matrix `D` with `‖D x z‖ ≤ ε / (δ - ε) · exp (δ d(x, z)) ‖A x z‖`; by the Schur test for the
quadratic form (`Matrix.norm_star_dotProduct_mulVec_le_of_row_col_sum_le`) the conjugate keeps the
lower bound `γ - ε K / (δ - ε)` (`Matrix.mul_re_dotProduct_le_re_dotProduct_exp_conj_mulVec`), and
a right inverse of a matrix with `c ‖v‖² ≤ Re ⟨v, B v⟩` has entries at most `c⁻¹`
(`Matrix.norm_apply_le_inv_of_mul_eq_one`, in `Mathlib/Analysis/Matrix/Coercive.lean`).

## Main results

* `Matrix.norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le`: the estimate above, and
  `Matrix.norm_inv_apply_le_of_weightedSchurNorm_le` (`t = 0`);
  `Matrix.weightedSchurNorm_inv_add_smul_one_le_of_weightedSchurNorm_le`: the same in a weighted
  Schur norm of the inverse, given summable tails `∑_y exp (-(ε - b) d(x, y)) ≤ κ`.
* `Matrix.norm_inv_add_smul_one_apply_le_of_norm_apply_le`: the form with entrywise decay
  `‖A x y‖ ≤ c exp (-δ d(x, y))`, tails `∑_y exp (-(δ / 4) d(x, y)) ≤ κ`, the constant
  `2 (γ + t)⁻¹` and any rate `ε ≤ δ / 2` with `4 ε c κ / δ ≤ γ / 2`.
* `L²` localization:
  `Matrix.norm_star_dotProduct_inv_add_smul_one_mulVec_le_of_weightedSchurNorm_le`. If
  `D ≤ d(z, z')` on the supports of `g` and `f`, then
  `‖⟨g, (A + t)⁻¹ f⟩‖ ≤ (γ + Re t - ε K / (δ - ε))⁻¹ e^{-ε D} ‖g‖ ‖f‖`; the general form is
  `Matrix.norm_star_dotProduct_inv_mulVec_le_of_exp_conj`, conjugating by `ε d(·, supp f)`.
* Hermitian `A`, second order: `Matrix.norm_inv_add_smul_one_apply_le_of_isHermitian` and
  `Matrix.norm_star_dotProduct_inv_add_smul_one_mulVec_le_of_isHermitian`, the same bounds with
  error `s ≥ sup_x ∑_y (cosh (ε d(x, y)) - 1) ‖A x y‖` in place of `ε K / (δ - ε)`, for
  `γ ‖v‖² ≤ Re ⟨v, A v⟩`. The Hermitian part of the conjugate has entries
  `cosh (a x - a y) A x y`
  (`Matrix.mul_re_dotProduct_le_re_dotProduct_exp_conj_mulVec_of_isHermitian`). For a Gram matrix
  `Dᴴ D` whose rows have supports of diameter `r` the error is at most `(cosh (ε r) - 1) α β`,
  `α`, `β` the row and column `ℓ¹` norms of `D`
  (`Matrix.sum_cosh_sub_one_mul_norm_conjTranspose_mul_self_apply_le`). For a
  nearest-neighbour Laplacian with hopping `h` the error is `2 d h (cosh ε - 1)`, so the rate
  `ε ∼ h^{-1/2}` is admissible, whereas the first-order error `ε K / (δ - ε)` forces `ε ∼ h⁻¹`.
* Weighted energy estimates for the derivative `D A⁻¹` of the inverse, with `‖D v‖² ≤ Re ⟨v, A v⟩`:
  `Matrix.norm_star_dotProduct_mulVec_inv_mulVec_le_of_exp_conj`. If the conjugate by `exp a`
  costs at most `s ≤ γ / 4` (`Re ⟨v, A v⟩ - s ‖v‖² ≤ Re ⟨v, exp a · A · exp (-a) v⟩`, for Hermitian
  `A` `Matrix.re_dotProduct_mulVec_sub_le_re_dotProduct_exp_conj_mulVec_of_isHermitian`), the
  commutator `exp a' · D · exp (-a) - D` has norm at most `η`, `a = 0` on the support of `f` and
  `a' ≥ D₀` on the support of `g`, then
  `‖⟨g, D A⁻¹ f⟩‖ ≤ (16 / γ + 32 η² / γ²)^{1/2} e^{-D₀} ‖g‖ ‖f‖`; for `D A⁻¹ Dᴴ`,
  `Matrix.norm_star_dotProduct_mulVec_inv_mulVec_conjTranspose_mulVec_le_of_exp_conj`, with the
  constant `√8 (1 + 2 η² / γ)`; `A⁻¹ Dᴴ` by adjunction
  (`Matrix.star_dotProduct_inv_mulVec_conjTranspose_mulVec`).
* Restriction: `Matrix.norm_inv_submatrix_add_smul_one_apply_le`, the same bound for
  `(A.submatrix e e + t)⁻¹`, `e` injective, with the same constants.
* Domain difference: `Matrix.norm_inv_submatrix_apply_sub_inv_apply_le`. For `s : Finset ι` and
  `x, x' ∈ s`, the inverses on `s` and on `ι` differ by at most
  `C² K κ exp (-(ε / 4) (d(x, x') + d(x, sᶜ) + d(x', sᶜ)))`, from the geometric resolvent identity
  `Matrix.inv_submatrix_apply_eq`.
* Perturbation localized near a set: `Matrix.norm_inv_add_add_smul_one_apply_sub_le`. If the
  weighted row norm of `B` for the weight `exp (ε (d(z, w) + D z + D w))` is at most `K_B`, with
  `D ≥ 0` `1`-Lipschitz (e.g. the distance to a set), then the inverses of `A + B + t` and `A + t`
  differ by at most `C C' K_B κ exp (-(ε / 4) (d(x, x') + D x + D x'))`; the same holds for the
  restrictions to `e : ι' → ι` injective, with the same constants
  (`Matrix.norm_inv_submatrix_add_add_smul_one_apply_sub_le`).
* `Matrix.sum_exp_mul_mul_exp_le`: the summation of three-factor chains behind the last two.

Here `C = (γ + Re t - ε K / (δ - ε))⁻¹`, and `κ` bounds `∑_z exp (-(ε / 2) d(x, z))` uniformly in
`x`. A finite-range matrix, `A x y = 0` for `d(x, y) > r`, has weighted row and column norms at
most `exp (δ r)` times the unweighted ones (`Matrix.weightedRowNorm_expWeight_le_of_apply_eq_zero`,
`Matrix.weightedColNorm_expWeight_le_of_apply_eq_zero`), so the hypothesis holds with a constant
independent of the number of indices.

## Provenance

Ported from balaban-lean `Balaban/Green/CombesThomas.lean` at `7721834`, together with
`Restriction.lean`, `GeometricResolvent.lean`, `Summation.lean`,
`DomainDifference.lean` and `Perturbation.lean` of the same directory (Scott Armstrong, Apache 2.0;
`Coercive.lean` is ported to `Mathlib/Analysis/Matrix/Coercive.lean`;
the route follows Armstrong–Loher, `scottnarmstrong/Frohlich-Spencer` `b47bc3d`). Changes in the
port: scalars in any `RCLike` field instead of `ℂ`; the lower bound is the `PosSemidef` statement
of Mathlib; the decay hypothesis is a weighted Schur norm (`Matrix.weightedSchurNorm`) and the
conjugation error is bounded by `ε / (δ - ε)` times it, so that the entrywise form with ball sums
is a corollary; any shift `t : 𝕜`; conjugation by Mathlib's `Matrix.diagonal`; the resolvent
identity is proved from `B⁻¹ * B = 1` on block entries; the domain-difference and perturbation
bounds carry the factor `exp (-(ε / 4) d(x, x'))` in addition to the distances to the boundary, and
are reduced to one summation lemma.

## References

* J. M. Combes, L. Thomas, *Asymptotic behaviour of eigenfunctions for multiparticle Schrödinger
  operators*, Comm. Math. Phys. 34 (1973) 251–270.
* M. Aizenman, S. Warzel, *Random Operators*, AMS (2015), §10.2.
-/

@[expose] public section

open Finset RCLike
open scoped ComplexOrder NNReal

/-! ### Two elementary bounds on the exponential -/

namespace Real

/-- `|exp s - 1| ≤ exp |s| - 1`. -/
theorem abs_exp_sub_one_le_exp_abs_sub_one (s : ℝ) : |exp s - 1| ≤ exp |s| - 1 := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [add_one_le_exp s])]
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [exp_le_one_iff.2 h])]
    linarith [add_one_le_exp s, add_one_le_exp (-s)]

/-- The tangent inequality at `1` gives the conjugation cost
`exp (ε t) - 1 ≤ ε / (exp 1 * (δ - ε)) * exp (δ t)`. -/
theorem exp_mul_sub_one_le_div_exp_one_mul_exp {ε δ : ℝ}
    (hε : 0 ≤ ε) (hεδ : ε < δ) (t : ℝ) :
    exp (ε * t) - 1 ≤ ε / (exp 1 * (δ - ε)) * exp (δ * t) := by
  have hd : 0 < δ - ε := by linarith
  have h1 : exp (ε * t) - 1 ≤ ε * t * exp (ε * t) := by
    have h2 : exp (-(ε * t)) * exp (ε * t) = 1 := by rw [← exp_add]; simp
    nlinarith [add_one_le_exp (-(ε * t)), exp_pos (ε * t)]
  have h3 : t ≤ exp ((δ - ε) * t - 1) / (δ - ε) := by
    rw [le_div_iff₀ hd]
    linarith [add_one_le_exp ((δ - ε) * t - 1)]
  calc exp (ε * t) - 1 ≤ ε * t * exp (ε * t) := h1
    _ ≤ ε * (exp ((δ - ε) * t - 1) / (δ - ε)) * exp (ε * t) := by gcongr
    _ = ε / (exp 1 * (δ - ε)) * exp (δ * t) := by
        rw [exp_sub, show δ * t = (δ - ε) * t + ε * t by ring, exp_add]
        field_simp

/-- For `0 ≤ ε < δ`: `exp (ε t) - 1 ≤ ε / (δ - ε) · exp (δ t)`. -/
theorem exp_mul_sub_one_le_div_mul_exp {ε δ : ℝ} (hε : 0 ≤ ε) (hεδ : ε < δ) (t : ℝ) :
    exp (ε * t) - 1 ≤ ε / (δ - ε) * exp (δ * t) := by
  refine (exp_mul_sub_one_le_div_exp_one_mul_exp hε hεδ t).trans ?_
  gcongr
  exact le_mul_of_one_le_left (sub_nonneg.2 hεδ.le) (one_le_exp (by norm_num))

end Real

namespace Matrix

variable {ι ι' 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-! ### Conjugation by a diagonal exponential -/

theorem diagonal_exp_mul_diagonal_exp_neg (a : ι → ℝ) :
    diagonal (fun z ↦ (Real.exp (a z) : 𝕜)) * diagonal (fun z ↦ (Real.exp (-a z) : 𝕜)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext z
  rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]

theorem diagonal_exp_neg_mul_diagonal_exp (a : ι → ℝ) :
    diagonal (fun z ↦ (Real.exp (-a z) : 𝕜)) * diagonal (fun z ↦ (Real.exp (a z) : 𝕜)) = 1 := by
  simpa using diagonal_exp_mul_diagonal_exp_neg (𝕜 := 𝕜) (fun z ↦ -a z)

/-- A shift by `t` commutes with conjugation by `exp a` and adds `Re t` to a lower bound. -/
theorem add_re_mul_re_dotProduct_le_of_exp_conj {A : Matrix ι ι 𝕜} {c : ℝ} {a : ι → ℝ}
    (hconj : ∀ v, c * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ ((diagonal (fun z ↦ (Real.exp (a z) : 𝕜)) *
      A * diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))) *ᵥ v))) (t : 𝕜) (v : ι → 𝕜) :
    (c + re t) * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ ((diagonal (fun z ↦ (Real.exp (a z) : 𝕜)) *
      (A + t • 1) * diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))) *ᵥ v)) := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    diagonal_exp_mul_diagonal_exp_neg, re_dotProduct_add_smul_one_mulVec, add_mul]
  linarith [hconj v]

/-- The conjugate `exp a · B · exp (-a)` of an invertible matrix has the right inverse
`exp a · B⁻¹ · exp (-a)`. -/
theorem exp_conj_mul_exp_conj_inv {B : Matrix ι ι 𝕜} (hB : IsUnit B) (a : ι → ℝ) :
    (diagonal (fun z ↦ (Real.exp (a z) : 𝕜)) * B * diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))) *
      (diagonal (fun z ↦ (Real.exp (a z) : 𝕜)) * B⁻¹ *
        diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))) = 1 := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_exp_neg_mul_diagonal_exp,
    Matrix.one_mul, ← Matrix.mul_assoc B, mul_nonsing_inv B ((isUnit_iff_isUnit_det B).1 hB),
    Matrix.one_mul, diagonal_exp_mul_diagonal_exp_neg]

/-- **Localized `L²` bound from a conjugated lower bound.** Let `B` be invertible, let `a` vanish
on the support of `f` and be at least `D` on the support of `g`, and let `exp a · B · exp (-a)`
satisfy `c ‖v‖² ≤ Re ⟨v, · v⟩`, `c > 0`. Then `‖⟨g, B⁻¹ f⟩‖ ≤ c⁻¹ e^{-D} ‖g‖ ‖f‖`. -/
theorem norm_star_dotProduct_inv_mulVec_le_of_exp_conj {B : Matrix ι ι 𝕜} (hB : IsUnit B) {c : ℝ}
    (hc : 0 < c) {a : ι → ℝ} (hconj : ∀ v, c * re (star v ⬝ᵥ v) ≤
      re (star v ⬝ᵥ ((diagonal (fun z ↦ (Real.exp (a z) : 𝕜)) * B *
        diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))) *ᵥ v))) {D : ℝ} {f g : ι → 𝕜}
    (hf : ∀ z, f z ≠ 0 → a z = 0) (hg : ∀ z, g z ≠ 0 → D ≤ a z) :
    ‖star g ⬝ᵥ (B⁻¹ *ᵥ f)‖ ≤
      c⁻¹ * Real.exp (-D) * (Real.sqrt (re (star g ⬝ᵥ g)) * Real.sqrt (re (star f ⬝ᵥ f))) := by
  set W := diagonal (fun z ↦ (Real.exp (a z) : 𝕜))
  set W' := diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))
  set M := W * B * W'
  have hMinv : M⁻¹ = W * B⁻¹ * W' := inv_eq_right_inv (exp_conj_mul_exp_conj_inv hB a)
  have hWW' : W' * W = 1 := diagonal_exp_neg_mul_diagonal_exp a
  have hBinv : B⁻¹ = W' * M⁻¹ * W := by
    rw [hMinv]
    simp only [Matrix.mul_assoc, hWW', Matrix.mul_one]
    rw [← Matrix.mul_assoc, hWW', Matrix.one_mul]
  have hWf : W *ᵥ f = f := by
    funext z
    rw [mulVec_diagonal]
    by_cases hz : f z = 0
    · rw [hz, mul_zero]
    · rw [hf z hz, Real.exp_zero, ofReal_one, one_mul]
  have hpair : star g ⬝ᵥ (B⁻¹ *ᵥ f) = star (W' *ᵥ g) ⬝ᵥ (M⁻¹ *ᵥ f) := by
    rw [hBinv, ← mulVec_mulVec, ← mulVec_mulVec, hWf]
    simp only [W', dotProduct, mulVec_diagonal, Pi.star_apply, star_mul', RCLike.star_def,
      conj_ofReal]
    exact sum_congr rfl fun z _ ↦ by ring
  have hg0 := re_star_dotProduct_self g ▸ sum_nonneg fun i _ ↦ by positivity
  have hf0 := re_star_dotProduct_self f ▸ sum_nonneg fun i _ ↦ by positivity
  have hW'g : re (star (W' *ᵥ g) ⬝ᵥ (W' *ᵥ g)) ≤ Real.exp (-D) ^ 2 * re (star g ⬝ᵥ g) := by
    rw [re_star_dotProduct_self, re_star_dotProduct_self, mul_sum]
    refine sum_le_sum fun z _ ↦ ?_
    rw [mulVec_diagonal, norm_mul, norm_ofReal, abs_of_pos (Real.exp_pos _), mul_pow]
    by_cases hz : g z = 0
    · simp [hz]
    · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le ?_ 2)
        (by positivity)
      exact Real.exp_le_exp.2 (neg_le_neg (hg z hz))
  have hMf := re_star_dotProduct_inv_mulVec_le hc hconj f
  rw [hpair]
  refine (norm_star_dotProduct_le _ _).trans ?_
  calc Real.sqrt (re (star (W' *ᵥ g) ⬝ᵥ (W' *ᵥ g))) * Real.sqrt (re (star (M⁻¹ *ᵥ f) ⬝ᵥ (M⁻¹ *ᵥ f)))
      ≤ Real.sqrt (Real.exp (-D) ^ 2 * re (star g ⬝ᵥ g)) *
          Real.sqrt (c⁻¹ ^ 2 * re (star f ⬝ᵥ f)) := by
        gcongr
    _ = c⁻¹ * Real.exp (-D) * (Real.sqrt (re (star g ⬝ᵥ g)) * Real.sqrt (re (star f ⬝ᵥ f))) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_sq (inv_pos.2 hc).le]
        ring

/-! ### Weighted energy estimates: the derivative of the inverse -/

section Derivative

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- Pairing against an exponential weight: `⟨g, w⟩ = ⟨e^{-a} g, e^{a} w⟩`. -/
theorem star_dotProduct_eq_exp_neg_exp (a : ι → ℝ) (g w : ι → 𝕜) :
    star g ⬝ᵥ w = star (diagonal (fun z ↦ (Real.exp (-a z) : 𝕜)) *ᵥ g) ⬝ᵥ
      (diagonal (fun z ↦ (Real.exp (a z) : 𝕜)) *ᵥ w) := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, star_mul', RCLike.star_def,
    conj_ofReal]
  refine sum_congr rfl fun z _ ↦ ?_
  have h : (Real.exp (-a z) : 𝕜) * Real.exp (a z) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one]
  linear_combination (-((starRingEnd 𝕜) (g z) * w z)) * h

omit [DecidableEq κ] in
/-- An exponential weight at least `D` on the support of `g` damps it:
`‖e^{-a} g‖² ≤ e^{-2D} ‖g‖²`. -/
theorem re_star_dotProduct_exp_neg_mulVec_le {a : ι → ℝ} {D : ℝ} {g : ι → 𝕜}
    (hg : ∀ z, g z ≠ 0 → D ≤ a z) :
    re (star (diagonal (fun z ↦ (Real.exp (-a z) : 𝕜)) *ᵥ g) ⬝ᵥ
        (diagonal (fun z ↦ (Real.exp (-a z) : 𝕜)) *ᵥ g)) ≤
      Real.exp (-D) ^ 2 * re (star g ⬝ᵥ g) := by
  rw [re_star_dotProduct_self, re_star_dotProduct_self, mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  rw [mulVec_diagonal, norm_mul, norm_ofReal, abs_of_pos (Real.exp_pos _), mul_pow]
  by_cases hz : g z = 0
  · simp [hz]
  · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le ?_ 2)
      (by positivity)
    exact Real.exp_le_exp.2 (neg_le_neg (hg z hz))

omit [DecidableEq κ] in
/-- The weight `exp a` fixes the vectors supported where `a = 0`. -/
theorem mulVec_exp_of_eq_zero {a : ι → ℝ} {f : ι → 𝕜} (hf : ∀ z, f z ≠ 0 → a z = 0) :
    diagonal (fun z ↦ (Real.exp (a z) : 𝕜)) *ᵥ f = f := by
  funext z
  rw [mulVec_diagonal]
  by_cases hz : f z = 0
  · rw [hz, mul_zero]
  · rw [hf z hz, Real.exp_zero, ofReal_one, one_mul]

omit [DecidableEq κ] in
/-- **The weighted energy bound.** If `γ ‖v‖² ≤ Re ⟨v, A v⟩`, `‖D v‖² ≤ Re ⟨v, A v⟩` and the
conjugate `M = e^{a} A e^{-a}` satisfies `Re ⟨v, A v⟩ - s ‖v‖² ≤ Re ⟨v, M v⟩` with `s ≤ γ / 4`,
then `γ / 4 ‖v‖² + ‖D v‖² / 2 ≤ Re ⟨v, M v⟩`. -/
theorem weighted_energy_le_re_dotProduct_exp_conj_mulVec {A : Matrix ι ι 𝕜} {Dm : Matrix κ ι 𝕜}
    {γ s : ℝ} (hs : s ≤ γ / 4) (hA : ∀ v, γ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (hDm : ∀ v, re (star (Dm *ᵥ v) ⬝ᵥ (Dm *ᵥ v)) ≤ re (star v ⬝ᵥ (A *ᵥ v))) {a : ι → ℝ}
    (hconj : ∀ v, re (star v ⬝ᵥ (A *ᵥ v)) - s * re (star v ⬝ᵥ v) ≤
      re (star v ⬝ᵥ ((diagonal (fun z ↦ (Real.exp (a z) : 𝕜)) * A *
        diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))) *ᵥ v))) (v : ι → 𝕜) :
    γ / 4 * re (star v ⬝ᵥ v) + re (star (Dm *ᵥ v) ⬝ᵥ (Dm *ᵥ v)) / 2 ≤
      re (star v ⬝ᵥ ((diagonal (fun z ↦ (Real.exp (a z) : 𝕜)) * A *
        diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))) *ᵥ v)) := by
  have h1 := hA v
  have h2 := hDm v
  have h3 := hconj v
  have hX := re_star_dotProduct_nonneg v
  nlinarith [mul_le_mul_of_nonneg_right hs hX]

/-- **Localized `L²` decay of the derivative of the Green function.** Let `γ ‖v‖² ≤ Re ⟨v, A v⟩`,
`‖D v‖² ≤ Re ⟨v, A v⟩`, let the conjugate by `e^{a}` cost at most `s ≤ γ / 4`, and let the
commutator `e^{a'} D e^{-a} - D` have norm at most `η`. If `a = 0` on the support of `f` and
`a' ≥ D₀` on the support of `g`, then
`‖⟨g, D A⁻¹ f⟩‖ ≤ (16 / γ + 32 η² / γ²)^{1/2} e^{-D₀} ‖g‖ ‖f‖`. -/
theorem norm_star_dotProduct_mulVec_inv_mulVec_le_of_exp_conj {A : Matrix ι ι 𝕜}
    {Dm : Matrix κ ι 𝕜} {γ s η D₀ : ℝ} (hγ : 0 < γ) (hs : s ≤ γ / 4)
    (hA : ∀ v, γ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (hDm : ∀ v, re (star (Dm *ᵥ v) ⬝ᵥ (Dm *ᵥ v)) ≤ re (star v ⬝ᵥ (A *ᵥ v))) {a : ι → ℝ}
    {a' : κ → ℝ}
    (hconj : ∀ v, re (star v ⬝ᵥ (A *ᵥ v)) - s * re (star v ⬝ᵥ v) ≤
      re (star v ⬝ᵥ ((diagonal (fun z ↦ (Real.exp (a z) : 𝕜)) * A *
        diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))) *ᵥ v)))
    (hcomm : ∀ v, re (star ((diagonal (fun b ↦ (Real.exp (a' b) : 𝕜)) * Dm *
        diagonal (fun z ↦ (Real.exp (-a z) : 𝕜)) - Dm) *ᵥ v) ⬝ᵥ
          ((diagonal (fun b ↦ (Real.exp (a' b) : 𝕜)) * Dm *
            diagonal (fun z ↦ (Real.exp (-a z) : 𝕜)) - Dm) *ᵥ v)) ≤ η ^ 2 * re (star v ⬝ᵥ v))
    {f : ι → 𝕜} {g : κ → 𝕜} (hf : ∀ z, f z ≠ 0 → a z = 0) (hg : ∀ b, g b ≠ 0 → D₀ ≤ a' b) :
    ‖star g ⬝ᵥ (Dm *ᵥ (A⁻¹ *ᵥ f))‖ ≤ Real.sqrt (16 / γ + 32 * η ^ 2 / γ ^ 2) * Real.exp (-D₀) *
      (Real.sqrt (re (star g ⬝ᵥ g)) * Real.sqrt (re (star f ⬝ᵥ f))) := by
  set Wa := diagonal (fun z ↦ (Real.exp (a z) : 𝕜))
  set Wa' := diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))
  set Wb := diagonal (fun b ↦ (Real.exp (a' b) : 𝕜))
  set Wb' := diagonal (fun b ↦ (Real.exp (-a' b) : 𝕜))
  set C := Wb * Dm * Wa' - Dm
  have hU : IsUnit A := isUnit_of_mul_re_dotProduct_le hγ hA
  set u := A⁻¹ *ᵥ f
  have hAu : A *ᵥ u = f := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hU), one_mulVec]
  set u' := Wa *ᵥ u
  have hu : Wa' *ᵥ u' = u := by
    rw [mulVec_mulVec, diagonal_exp_neg_mul_diagonal_exp, one_mulVec]
  have hMu : (Wa * A * Wa') *ᵥ u' = f := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hu, hAu, mulVec_exp_of_eq_zero hf]
  have hX := re_star_dotProduct_nonneg u'
  have hY := re_star_dotProduct_nonneg (Dm *ᵥ u')
  have hF := re_star_dotProduct_nonneg f
  have hE := weighted_energy_le_re_dotProduct_exp_conj_mulVec hs hA hDm hconj u'
  rw [hMu] at hE
  have hCS := (re_le_norm _).trans (norm_star_dotProduct_le u' f)
  set X := re (star u' ⬝ᵥ u')
  set Y := re (star (Dm *ᵥ u') ⬝ᵥ (Dm *ᵥ u'))
  set F := re (star f ⬝ᵥ f)
  -- `‖u'‖ ≤ 4 γ⁻¹ ‖f‖` and `‖D u'‖² ≤ 8 γ⁻¹ ‖f‖²`
  have hsX : Real.sqrt X ≤ (γ / 4)⁻¹ * Real.sqrt F :=
    le_inv_mul_of_mul_sq_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by positivity) (by
      rw [Real.sq_sqrt hX]; nlinarith)
  have hXb : X ≤ 16 / γ ^ 2 * F := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsX 2
    rw [Real.sq_sqrt hX, mul_pow, Real.sq_sqrt hF] at this
    calc X ≤ (γ / 4)⁻¹ ^ 2 * F := this
      _ = 16 / γ ^ 2 * F := by field_simp; ring
  have hYb : Y ≤ 8 / γ * F := by
    have h1 : Real.sqrt X * Real.sqrt F ≤ (γ / 4)⁻¹ * F := by
      calc Real.sqrt X * Real.sqrt F ≤ (γ / 4)⁻¹ * Real.sqrt F * Real.sqrt F :=
            mul_le_mul_of_nonneg_right hsX (Real.sqrt_nonneg _)
        _ = (γ / 4)⁻¹ * F := by rw [mul_assoc, Real.mul_self_sqrt hF]
    have h2 : (γ / 4)⁻¹ * F = 4 / γ * F := by field_simp
    have h3 : 8 / γ * F = 2 * (4 / γ * F) := by ring
    have h4 : 0 ≤ γ / 4 * X := by positivity
    linarith
  -- the weighted derivative
  have hsplit : Wb *ᵥ (Dm *ᵥ u) = Dm *ᵥ u' + C *ᵥ u' := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hu]
    abel
  have hW : re (star (Wb *ᵥ (Dm *ᵥ u)) ⬝ᵥ (Wb *ᵥ (Dm *ᵥ u))) ≤
      (16 / γ + 32 * η ^ 2 / γ ^ 2) * F := by
    rw [hsplit]
    refine (re_star_dotProduct_add_le _ _).trans ?_
    have hC := hcomm u'
    have hη : 0 ≤ η ^ 2 := sq_nonneg η
    calc 2 * Y + 2 * re (star (C *ᵥ u') ⬝ᵥ (C *ᵥ u')) ≤ 2 * (8 / γ * F) + 2 * (η ^ 2 * X) := by
          gcongr
      _ ≤ 2 * (8 / γ * F) + 2 * (η ^ 2 * (16 / γ ^ 2 * F)) := by gcongr
      _ = (16 / γ + 32 * η ^ 2 / γ ^ 2) * F := by ring
  rw [star_dotProduct_eq_exp_neg_exp a' g (Dm *ᵥ u)]
  refine (norm_star_dotProduct_le _ _).trans ?_
  have hg' := re_star_dotProduct_exp_neg_mulVec_le (𝕜 := 𝕜) hg
  have hG := re_star_dotProduct_nonneg g
  calc Real.sqrt (re (star (Wb' *ᵥ g) ⬝ᵥ (Wb' *ᵥ g))) *
        Real.sqrt (re (star (Wb *ᵥ (Dm *ᵥ u)) ⬝ᵥ (Wb *ᵥ (Dm *ᵥ u))))
      ≤ Real.sqrt (Real.exp (-D₀) ^ 2 * re (star g ⬝ᵥ g)) *
          Real.sqrt ((16 / γ + 32 * η ^ 2 / γ ^ 2) * F) := by
        gcongr
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (Real.exp_pos _).le]
        ring

/-- **Localized `L²` decay of the doubly differentiated Green function** `D A⁻¹ Dᴴ`. Under the
hypotheses of `Matrix.norm_star_dotProduct_mulVec_inv_mulVec_le_of_exp_conj`, together with the
bound `η` for the opposite commutator `e^{-a'} D e^{a} - D`, if `a' = 0` on the support of `h` and
`a' ≥ D₀` on the support of `g`, then
`‖⟨g, D A⁻¹ Dᴴ h⟩‖ ≤ √8 (1 + 2 η² / γ) e^{-D₀} ‖g‖ ‖h‖`. -/
theorem norm_star_dotProduct_mulVec_inv_mulVec_conjTranspose_mulVec_le_of_exp_conj
    {A : Matrix ι ι 𝕜} {Dm : Matrix κ ι 𝕜} {γ s η D₀ : ℝ} (hγ : 0 < γ) (hs : s ≤ γ / 4)
    (hA : ∀ v, γ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (hDm : ∀ v, re (star (Dm *ᵥ v) ⬝ᵥ (Dm *ᵥ v)) ≤ re (star v ⬝ᵥ (A *ᵥ v))) {a : ι → ℝ}
    {a' : κ → ℝ}
    (hconj : ∀ v, re (star v ⬝ᵥ (A *ᵥ v)) - s * re (star v ⬝ᵥ v) ≤
      re (star v ⬝ᵥ ((diagonal (fun z ↦ (Real.exp (a z) : 𝕜)) * A *
        diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))) *ᵥ v)))
    (hcomm : ∀ v, re (star ((diagonal (fun b ↦ (Real.exp (a' b) : 𝕜)) * Dm *
        diagonal (fun z ↦ (Real.exp (-a z) : 𝕜)) - Dm) *ᵥ v) ⬝ᵥ
          ((diagonal (fun b ↦ (Real.exp (a' b) : 𝕜)) * Dm *
            diagonal (fun z ↦ (Real.exp (-a z) : 𝕜)) - Dm) *ᵥ v)) ≤ η ^ 2 * re (star v ⬝ᵥ v))
    (hcomm' : ∀ v, re (star ((diagonal (fun b ↦ (Real.exp (-a' b) : 𝕜)) * Dm *
        diagonal (fun z ↦ (Real.exp (a z) : 𝕜)) - Dm) *ᵥ v) ⬝ᵥ
          ((diagonal (fun b ↦ (Real.exp (-a' b) : 𝕜)) * Dm *
            diagonal (fun z ↦ (Real.exp (a z) : 𝕜)) - Dm) *ᵥ v)) ≤ η ^ 2 * re (star v ⬝ᵥ v))
    {g h : κ → 𝕜} (hh : ∀ b, h b ≠ 0 → a' b = 0) (hg : ∀ b, g b ≠ 0 → D₀ ≤ a' b) :
    ‖star g ⬝ᵥ (Dm *ᵥ (A⁻¹ *ᵥ (Dmᴴ *ᵥ h)))‖ ≤ Real.sqrt 8 * (1 + 2 * η ^ 2 / γ) *
      Real.exp (-D₀) * (Real.sqrt (re (star g ⬝ᵥ g)) * Real.sqrt (re (star h ⬝ᵥ h))) := by
  set Wa := diagonal (fun z ↦ (Real.exp (a z) : 𝕜))
  set Wa' := diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))
  set Wb := diagonal (fun b ↦ (Real.exp (a' b) : 𝕜))
  set Wb' := diagonal (fun b ↦ (Real.exp (-a' b) : 𝕜))
  set C := Wb * Dm * Wa' - Dm
  set C' := Wb' * Dm * Wa - Dm
  have hU : IsUnit A := isUnit_of_mul_re_dotProduct_le hγ hA
  set u := A⁻¹ *ᵥ (Dmᴴ *ᵥ h)
  have hAu : A *ᵥ u = Dmᴴ *ᵥ h := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hU), one_mulVec]
  set u' := Wa *ᵥ u
  have hu : Wa' *ᵥ u' = u := by
    rw [mulVec_mulVec, diagonal_exp_neg_mul_diagonal_exp, one_mulVec]
  have hMu : (Wa * A * Wa') *ᵥ u' = Wa *ᵥ (Dmᴴ *ᵥ h) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hu, hAu]
  set X := re (star u' ⬝ᵥ u')
  set Y := re (star (Dm *ᵥ u') ⬝ᵥ (Dm *ᵥ u'))
  set H := re (star h ⬝ᵥ h)
  have hX := re_star_dotProduct_nonneg u'
  have hY := re_star_dotProduct_nonneg (Dm *ᵥ u')
  have hH := re_star_dotProduct_nonneg h
  have hE := weighted_energy_le_re_dotProduct_exp_conj_mulVec hs hA hDm hconj u'
  rw [hMu] at hE
  -- the source term: `⟨u', e^{a} Dᴴ h⟩ = ⟨(D + C') u', h⟩`
  have hsrc : star u' ⬝ᵥ (Wa *ᵥ (Dmᴴ *ᵥ h)) = star (Dm *ᵥ u' + C' *ᵥ u') ⬝ᵥ h := by
    have h1 : star u' ⬝ᵥ (Wa *ᵥ (Dmᴴ *ᵥ h)) = star (Wa *ᵥ u') ⬝ᵥ (Dmᴴ *ᵥ h) := by
      simp only [Wa, dotProduct, mulVec_diagonal, Pi.star_apply, star_mul', RCLike.star_def,
        conj_ofReal]
      exact sum_congr rfl fun z _ ↦ by ring
    have h2 : Dm *ᵥ u' + C' *ᵥ u' = Wb' *ᵥ (Dm *ᵥ (Wa *ᵥ u')) := by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      abel
    rw [h1, star_dotProduct_conjTranspose_mulVec, h2]
    simp only [Wb', dotProduct, mulVec_diagonal, Pi.star_apply, star_mul', RCLike.star_def,
      conj_ofReal]
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases hb : h b = 0
    · simp [hb]
    · rw [hh b hb, neg_zero, Real.exp_zero, ofReal_one, one_mul]
  have hC' := hcomm' u'
  have hsC' : Real.sqrt (re (star (C' *ᵥ u') ⬝ᵥ (C' *ᵥ u'))) ≤ |η| * Real.sqrt X := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hC'
  have hsum : Real.sqrt (re (star (Dm *ᵥ u' + C' *ᵥ u') ⬝ᵥ (Dm *ᵥ u' + C' *ᵥ u'))) ≤
      Real.sqrt Y + |η| * Real.sqrt X :=
    (sqrt_re_star_dotProduct_add_le _ _).trans (add_le_add_right hsC' _)
  have hCS : re (star u' ⬝ᵥ (Wa *ᵥ (Dmᴴ *ᵥ h))) ≤
      (Real.sqrt Y + |η| * Real.sqrt X) * Real.sqrt H := by
    rw [hsrc]
    refine (re_le_norm _).trans ((norm_star_dotProduct_le _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg _)
  -- `‖u'‖² ≤ 8 γ⁻¹ (1 + 2 η² / γ) ‖h‖²` and `‖D u'‖² ≤ 4 (1 + 2 η² / γ) ‖h‖²`
  set x := Real.sqrt X
  set y := Real.sqrt Y
  set k := Real.sqrt H
  have hx2 : x ^ 2 = X := Real.sq_sqrt hX
  have hy2 : y ^ 2 = Y := Real.sq_sqrt hY
  have hk2 : k ^ 2 = H := Real.sq_sqrt hH
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hη0 : 0 ≤ |η| := abs_nonneg η
  have hηsq : |η| ^ 2 = η ^ 2 := sq_abs η
  have hE' : γ / 4 * x ^ 2 + y ^ 2 / 2 ≤ (y + |η| * x) * k := by
    rw [hx2, hy2]; linarith
  have hA1 : y * k ≤ y ^ 2 / 4 + k ^ 2 := by nlinarith [sq_nonneg (y / 2 - k)]
  have hA2 : γ * (|η| * x * k) ≤ γ ^ 2 * x ^ 2 / 8 + 2 * η ^ 2 * k ^ 2 := by
    nlinarith [sq_nonneg (γ * x - 4 * |η| * k)]
  have hA2' : |η| * x * k ≤ γ * x ^ 2 / 8 + 2 * η ^ 2 / γ * k ^ 2 := by
    have : |η| * x * k ≤ (γ ^ 2 * x ^ 2 / 8 + 2 * η ^ 2 * k ^ 2) / γ := by
      rw [le_div_iff₀ hγ]; linarith
    calc |η| * x * k ≤ (γ ^ 2 * x ^ 2 / 8 + 2 * η ^ 2 * k ^ 2) / γ := this
      _ = γ * x ^ 2 / 8 + 2 * η ^ 2 / γ * k ^ 2 := by field_simp
  have hmain : γ / 8 * x ^ 2 + y ^ 2 / 4 ≤ (1 + 2 * η ^ 2 / γ) * k ^ 2 := by linarith
  have hc0 : 0 ≤ 2 * η ^ 2 / γ := by positivity
  have hxx : 0 ≤ γ / 8 * x ^ 2 := by positivity
  have hyy : 0 ≤ y ^ 2 / 4 := by positivity
  have hYb : Y ≤ 4 * (1 + 2 * η ^ 2 / γ) * H := by
    rw [← hy2, ← hk2]; linarith
  have hXb : η ^ 2 * X ≤ 2 * η ^ 2 / γ * (4 * (1 + 2 * η ^ 2 / γ) * H) := by
    have hXb' : γ * X ≤ 8 * (1 + 2 * η ^ 2 / γ) * H := by
      rw [← hx2, ← hk2]; linarith
    have : η ^ 2 * (γ * X) ≤ η ^ 2 * (8 * (1 + 2 * η ^ 2 / γ) * H) :=
      mul_le_mul_of_nonneg_left hXb' (sq_nonneg η)
    calc η ^ 2 * X = η ^ 2 * (γ * X) / γ := by field_simp
      _ ≤ η ^ 2 * (8 * (1 + 2 * η ^ 2 / γ) * H) / γ := by gcongr
      _ = 2 * η ^ 2 / γ * (4 * (1 + 2 * η ^ 2 / γ) * H) := by ring
  -- the weighted derivative
  have hsplit : Wb *ᵥ (Dm *ᵥ u) = Dm *ᵥ u' + C *ᵥ u' := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hu]
    abel
  have hW : re (star (Wb *ᵥ (Dm *ᵥ u)) ⬝ᵥ (Wb *ᵥ (Dm *ᵥ u))) ≤
      (Real.sqrt 8 * (1 + 2 * η ^ 2 / γ)) ^ 2 * H := by
    rw [hsplit]
    refine (re_star_dotProduct_add_le _ _).trans ?_
    have hC := hcomm u'
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    calc 2 * Y + 2 * re (star (C *ᵥ u') ⬝ᵥ (C *ᵥ u')) ≤ 2 * Y + 2 * (η ^ 2 * X) := by gcongr
      _ ≤ 2 * (4 * (1 + 2 * η ^ 2 / γ) * H) +
          2 * (2 * η ^ 2 / γ * (4 * (1 + 2 * η ^ 2 / γ) * H)) := by gcongr
      _ = 8 * (1 + 2 * η ^ 2 / γ) ^ 2 * H := by ring
  rw [star_dotProduct_eq_exp_neg_exp a' g (Dm *ᵥ u)]
  refine (norm_star_dotProduct_le _ _).trans ?_
  have hg' := re_star_dotProduct_exp_neg_mulVec_le (𝕜 := 𝕜) hg
  have hG := re_star_dotProduct_nonneg g
  calc Real.sqrt (re (star (Wb' *ᵥ g) ⬝ᵥ (Wb' *ᵥ g))) *
        Real.sqrt (re (star (Wb *ᵥ (Dm *ᵥ u)) ⬝ᵥ (Wb *ᵥ (Dm *ᵥ u))))
      ≤ Real.sqrt (Real.exp (-D₀) ^ 2 * re (star g ⬝ᵥ g)) *
          Real.sqrt ((Real.sqrt 8 * (1 + 2 * η ^ 2 / γ)) ^ 2 * H) := by
        gcongr
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_sq (by positivity)]
        ring


omit [DecidableEq κ] in
/-- For Hermitian `A`, `⟨g, A⁻¹ Dᴴ h⟩ = conj ⟨h, D A⁻¹ g⟩`: the decay of `A⁻¹ Dᴴ` is that of
`D A⁻¹`. -/
theorem star_dotProduct_inv_mulVec_conjTranspose_mulVec {A : Matrix ι ι 𝕜} (hH : A.IsHermitian)
    (Dm : Matrix κ ι 𝕜) (g : ι → 𝕜) (h : κ → 𝕜) :
    star g ⬝ᵥ (A⁻¹ *ᵥ (Dmᴴ *ᵥ h)) = star (star h ⬝ᵥ (Dm *ᵥ (A⁻¹ *ᵥ g))) := by
  have hinv : (A⁻¹)ᴴ = A⁻¹ := hH.inv
  conv_lhs => rw [← hinv]
  rw [star_dotProduct_conjTranspose_mulVec, star_dotProduct_conjTranspose_mulVec, star_dotProduct]

end Derivative

/-! ### Conjugation by a Lipschitz exponential -/

variable [PseudoMetricSpace ι]

/-- **Conjugation by a Lipschitz exponential keeps the lower bound up to `ε K / (δ - ε)`.** If
`γ ‖v‖² ≤ Re ⟨v, A v⟩`, the weighted Schur norm of `A` for the weight `exp (δ d)` is at most `K`,
and `|a x - a y| ≤ ε d(x, y)` with `0 ≤ ε < δ`, then `exp a · A · exp (-a)` satisfies the lower
bound with `γ - ε K / (δ - ε)`. -/
theorem mul_re_dotProduct_le_re_dotProduct_exp_conj_mulVec {A : Matrix ι ι 𝕜} {γ δ ε : ℝ}
    {K : ℝ≥0} (hA : ∀ v, γ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (hK : weightedSchurNorm (expWeight δ dist) A ≤ K) (hε : 0 ≤ ε) (hεδ : ε < δ) {a : ι → ℝ}
    (ha : ∀ x y, |a x - a y| ≤ ε * dist x y) (v : ι → 𝕜) :
    (γ - ε * K / (δ - ε)) * re (star v ⬝ᵥ v) ≤
      re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))) *ᵥ v)) := by
  set D : Matrix ι ι 𝕜 := diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
    diagonal (fun x ↦ (Real.exp (-a x) : 𝕜)) - A with hD
  have hDapp : ∀ x y, D x y = ((Real.exp (a x - a y) - 1 : ℝ) : 𝕜) * A x y := by
    intro x y
    rw [hD, Matrix.sub_apply, mul_diagonal, diagonal_mul, sub_eq_add_neg (a x), Real.exp_add]
    push_cast
    ring
  have hDle : ∀ x y, ‖D x y‖ ≤ ε / (δ - ε) * (Real.exp (δ * dist x y) * ‖A x y‖) := by
    intro x y
    rw [hDapp, norm_mul, norm_ofReal, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc |Real.exp (a x - a y) - 1| ≤ Real.exp |a x - a y| - 1 :=
          Real.abs_exp_sub_one_le_exp_abs_sub_one _
      _ ≤ Real.exp (ε * dist x y) - 1 := by gcongr; exact ha x y
      _ ≤ ε / (δ - ε) * Real.exp (δ * dist x y) :=
          Real.exp_mul_sub_one_le_div_mul_exp hε hεδ _
  have hrowK : ∀ x : ι, ∑ y, Real.exp (δ * dist x y) * ‖A x y‖ ≤ K := fun x ↦ by
    have h := (sum_le_weightedRowNorm (w := expWeight δ dist) (A := A) x).trans
      (weightedRowNorm_le_weightedSchurNorm.trans hK)
    rw [← NNReal.coe_le_coe, NNReal.coe_sum] at h
    simpa using h
  have hcolK : ∀ y, ∑ x, Real.exp (δ * dist x y) * ‖A x y‖ ≤ K := fun y ↦ by
    have h := (sum_le_weightedColNorm (w := expWeight δ dist) (A := A) y).trans
      (weightedColNorm_le_weightedSchurNorm.trans hK)
    rw [← NNReal.coe_le_coe, NNReal.coe_sum] at h
    simpa using h
  have hq : 0 ≤ ε / (δ - ε) := div_nonneg hε (by linarith)
  have hrow : ∀ x, ∑ y, ‖D x y‖ ≤ ε * K / (δ - ε) := fun x ↦ calc
    ∑ y, ‖D x y‖ ≤ ∑ y, ε / (δ - ε) * (Real.exp (δ * dist x y) * ‖A x y‖) :=
        sum_le_sum fun y _ ↦ hDle x y
    _ = ε / (δ - ε) * ∑ y, Real.exp (δ * dist x y) * ‖A x y‖ := (mul_sum _ _ _).symm
    _ ≤ ε / (δ - ε) * K := mul_le_mul_of_nonneg_left (hrowK x) hq
    _ = ε * K / (δ - ε) := by ring
  have hcol : ∀ y, ∑ x, ‖D x y‖ ≤ ε * K / (δ - ε) := fun y ↦ calc
    ∑ x, ‖D x y‖ ≤ ∑ x, ε / (δ - ε) * (Real.exp (δ * dist x y) * ‖A x y‖) :=
        sum_le_sum fun x _ ↦ hDle x y
    _ = ε / (δ - ε) * ∑ x, Real.exp (δ * dist x y) * ‖A x y‖ := (mul_sum _ _ _).symm
    _ ≤ ε / (δ - ε) * K := mul_le_mul_of_nonneg_left (hcolK y) hq
    _ = ε * K / (δ - ε) := by ring
  have hR0 : 0 ≤ ε * K / (δ - ε) := div_nonneg (by positivity) (by linarith)
  have hS := norm_star_dotProduct_mulVec_le_of_row_col_sum_le hR0 hrow hcol v
  rw [Real.sqrt_mul_self hR0] at hS
  have hsplit : diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
      diagonal (fun x ↦ (Real.exp (-a x) : 𝕜)) = A + D := by
    rw [hD, add_sub_cancel]
  rw [hsplit, add_mulVec, dotProduct_add, map_add, re_star_dotProduct_self]
  have h1 := hA v
  rw [re_star_dotProduct_self] at h1
  have h2 := neg_le_of_abs_le ((abs_re_le_norm (star v ⬝ᵥ (D *ᵥ v))).trans hS)
  rw [sub_mul]
  linarith

/-- **Entries of the inverse from a conjugated lower bound.** If `B` is invertible and its
conjugate by `exp (ε d(·, y))` satisfies `c ‖v‖² ≤ Re ⟨v, · v⟩`, `c > 0`, then
`‖B⁻¹ x y‖ ≤ c⁻¹ exp (-ε d(x, y))`. -/
theorem norm_inv_apply_le_of_exp_conj {B : Matrix ι ι 𝕜} (hB : IsUnit B) {c ε : ℝ} (hc : 0 < c)
    (y : ι) (hconj : ∀ v, c * re (star v ⬝ᵥ v) ≤
      re (star v ⬝ᵥ ((diagonal (fun z ↦ (Real.exp (ε * dist z y) : 𝕜)) * B *
        diagonal (fun z ↦ (Real.exp (-(ε * dist z y)) : 𝕜))) *ᵥ v))) (x : ι) :
    ‖B⁻¹ x y‖ ≤ c⁻¹ * Real.exp (-(ε * dist x y)) := by
  have hent := norm_apply_le_inv_of_mul_eq_one hc hconj
    (exp_conj_mul_exp_conj_inv hB fun z ↦ ε * dist z y) x y
  rw [mul_diagonal, diagonal_mul] at hent
  simp only [dist_self, mul_zero, neg_zero, Real.exp_zero, ofReal_one, mul_one, norm_mul,
    norm_ofReal, abs_of_pos (Real.exp_pos _)] at hent
  calc ‖B⁻¹ x y‖ = Real.exp (-(ε * dist x y)) * (Real.exp (ε * dist x y) * ‖B⁻¹ x y‖) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(ε * dist x y)) * c⁻¹ := mul_le_mul_of_nonneg_left hent (Real.exp_pos _).le
    _ = c⁻¹ * Real.exp (-(ε * dist x y)) := mul_comm _ _

omit [Fintype ι] [DecidableEq ι] in
/-- A function `ε d(·, y)` is `ε`-Lipschitz. -/
theorem abs_mul_dist_sub_mul_dist_le {ε : ℝ} (hε : 0 ≤ ε) (x x' y : ι) :
    |ε * dist x y - ε * dist x' y| ≤ ε * dist x x' := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hε]
  exact mul_le_mul_of_nonneg_left (abs_dist_sub_le x x' y) hε

omit [Fintype ι] [DecidableEq ι] in
/-- A function `ε d(·, S)` is `ε`-Lipschitz. -/
theorem abs_mul_infDist_sub_mul_infDist_le {ε : ℝ} (hε : 0 ≤ ε) (S : Set ι) (x x' : ι) :
    |ε * Metric.infDist x S - ε * Metric.infDist x' S| ≤ ε * dist x x' := by
  have h := (Metric.lipschitz_infDist_pt S).dist_le_mul x x'
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
  rw [← mul_sub, abs_mul, abs_of_nonneg hε]
  exact mul_le_mul_of_nonneg_left h hε

/-- **The Combes–Thomas estimate.** If the Hermitian part of `A` is at least `γ`, the weighted
Schur norm of `A` for the weight `exp (δ d)` is at most `K`, `0 ≤ ε < δ` and
`ε K / (δ - ε) < γ + Re t`, then
`‖(A + t)⁻¹ x y‖ ≤ (γ + Re t - ε K / (δ - ε))⁻¹ exp (-ε d(x, y))`. -/
theorem norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le {A : Matrix ι ι 𝕜} {γ δ ε : ℝ}
    {K : ℝ≥0} (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef)
    (hK : weightedSchurNorm (expWeight δ dist) A ≤ K) (hε : 0 ≤ ε) (hεδ : ε < δ) {t : 𝕜}
    (ht : ε * K / (δ - ε) < γ + re t) (x y : ι) :
    ‖(A + t • 1)⁻¹ x y‖ ≤ (γ + re t - ε * K / (δ - ε))⁻¹ * Real.exp (-(ε * dist x y)) := by
  have hR0 : 0 ≤ ε * K / (δ - ε) := div_nonneg (by positivity) (by linarith)
  refine norm_inv_apply_le_of_exp_conj (isUnit_add_smul_one_of_posSemidef hA (by linarith))
    (c := γ + re t - ε * K / (δ - ε)) (by linarith) y (fun v ↦ ?_) x
  refine le_of_eq_of_le (by ring) (add_re_mul_re_dotProduct_le_of_exp_conj
    (c := γ - ε * K / (δ - ε)) (fun v ↦ ?_) t v)
  exact mul_re_dotProduct_le_re_dotProduct_exp_conj_mulVec
    (mul_re_dotProduct_le_re_dotProduct_mulVec hA) hK hε hεδ
    (abs_mul_dist_sub_mul_dist_le hε · · y) v

/-- **The Combes–Thomas estimate** for `A⁻¹`: if the Hermitian part of `A` is at least `γ`, the
weighted Schur norm of `A` for `exp (δ d)` is at most `K`, `0 ≤ ε < δ` and `ε K / (δ - ε) < γ`, then
`‖A⁻¹ x y‖ ≤ (γ - ε K / (δ - ε))⁻¹ exp (-ε d(x, y))`. -/
theorem norm_inv_apply_le_of_weightedSchurNorm_le {A : Matrix ι ι 𝕜} {γ δ ε : ℝ} {K : ℝ≥0}
    (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef)
    (hK : weightedSchurNorm (expWeight δ dist) A ≤ K) (hε : 0 ≤ ε) (hεδ : ε < δ)
    (hγ : ε * K / (δ - ε) < γ) (x y : ι) :
    ‖A⁻¹ x y‖ ≤ (γ - ε * K / (δ - ε))⁻¹ * Real.exp (-(ε * dist x y)) := by
  simpa using norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le hA hK hε hεδ (t := 0)
    (by simpa using hγ) x y

/-- **The Combes–Thomas estimate in a weighted Schur norm.** Under the hypotheses of
`Matrix.norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le`, if
`∑_y exp (-(ε - b) d(x, y)) ≤ κ` for every `x`, the weighted Schur norm of `(A + t)⁻¹` for the
weight `exp (b d)` is at most `(γ + Re t - ε K / (δ - ε))⁻¹ κ`. -/
theorem weightedSchurNorm_inv_add_smul_one_le_of_weightedSchurNorm_le {A : Matrix ι ι 𝕜}
    {γ δ ε b : ℝ} {K κ : ℝ≥0} (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef)
    (hK : weightedSchurNorm (expWeight δ dist) A ≤ K) (hε : 0 ≤ ε) (hεδ : ε < δ) {t : 𝕜}
    (ht : ε * K / (δ - ε) < γ + re t) (hκ : ∀ x : ι, ∑ y, Real.exp (-((ε - b) * dist x y)) ≤ κ) :
    weightedSchurNorm (expWeight b dist) (A + t • 1)⁻¹ ≤
      Real.toNNReal (γ + re t - ε * K / (δ - ε))⁻¹ * κ := by
  have hc : 0 ≤ (γ + re t - ε * K / (δ - ε))⁻¹ := inv_nonneg.2 (by linarith)
  have hent : ∀ x y, ‖(A + t • 1)⁻¹ x y‖ ≤
      (Real.toNNReal (γ + re t - ε * K / (δ - ε))⁻¹ : ℝ) * Real.exp (-(ε * dist x y)) :=
    fun x y ↦ by
      rw [Real.coe_toNNReal _ hc]
      exact norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le hA hK hε hεδ ht x y
  refine weightedSchurNorm_le_iff.2 ⟨weightedRowNorm_expWeight_le_of_norm_apply_le hent hκ,
    weightedColNorm_expWeight_le_of_norm_apply_le hent fun y ↦ ?_⟩
  simpa only [dist_comm] using hκ y

/-- **The Combes–Thomas estimate from entrywise decay.** If the Hermitian part of `A` is at least
`γ > 0`, `‖A x y‖ ≤ c exp (-δ d(x, y))`, `∑_y exp (-(δ / 4) d(x, y)) ≤ κ` for every `x`, and
`0 ≤ ε ≤ δ / 2` with `4 ε c κ / δ ≤ γ / 2`, then for `t ≥ 0`
`‖(A + t)⁻¹ x y‖ ≤ 2 (γ + t)⁻¹ exp (-ε d(x, y))`. -/
theorem norm_inv_add_smul_one_apply_le_of_norm_apply_le {A : Matrix ι ι 𝕜} {γ c δ κ ε t : ℝ}
    (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef) (hγ : 0 < γ) (hc : 0 ≤ c) (hδ : 0 < δ)
    (hAc : ∀ x y, ‖A x y‖ ≤ c * Real.exp (-(δ * dist x y)))
    (hκ : ∀ x : ι, ∑ y, Real.exp (-(δ / 4 * dist x y)) ≤ κ) (hε : 0 ≤ ε) (hεδ : ε ≤ δ / 2)
    (hεγ : 4 * ε * c * κ / δ ≤ γ / 2) (ht : 0 ≤ t) (x y : ι) :
    ‖(A + (t : 𝕜) • 1)⁻¹ x y‖ ≤ 2 * (γ + t)⁻¹ * Real.exp (-(ε * dist x y)) := by
  have hκ0 : 0 ≤ κ := (sum_nonneg fun y _ ↦ (Real.exp_pos _).le).trans (hκ x)
  have hrate : δ - 3 * δ / 4 = δ / 4 := by ring
  have hAc' : ∀ x y, ‖A x y‖ ≤ (c.toNNReal : ℝ) * Real.exp (-(δ * dist x y)) := fun x y ↦ by
    rw [Real.coe_toNNReal _ hc]
    exact hAc x y
  have hκ' : ∀ x : ι, ∑ y, Real.exp (-((δ - 3 * δ / 4) * dist x y)) ≤ (κ.toNNReal : ℝ) := fun x ↦ by
    rw [Real.coe_toNNReal _ hκ0, hrate]
    exact hκ x
  have hK : weightedSchurNorm (expWeight (3 * δ / 4) dist) A ≤ c.toNNReal * κ.toNNReal :=
    weightedSchurNorm_le_iff.2 ⟨weightedRowNorm_expWeight_le_of_norm_apply_le hAc' hκ',
      weightedColNorm_expWeight_le_of_norm_apply_le hAc' fun y ↦ by
        simpa only [dist_comm] using hκ' y⟩
  have hKc : ((c.toNNReal * κ.toNNReal : ℝ≥0) : ℝ) = c * κ := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hc, Real.coe_toNNReal _ hκ0]
  have hδε : δ / 4 ≤ 3 * δ / 4 - ε := by linarith
  have herr : ε * ((c.toNNReal * κ.toNNReal : ℝ≥0) : ℝ) / (3 * δ / 4 - ε) ≤ γ / 2 := by
    rw [hKc]
    calc ε * (c * κ) / (3 * δ / 4 - ε) ≤ ε * (c * κ) / (δ / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hδε
      _ = 4 * ε * c * κ / δ := by field_simp
      _ ≤ γ / 2 := hεγ
  have h := norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le (t := (t : 𝕜)) hA hK hε
    (by linarith) (by rw [ofReal_re]; linarith) x y
  rw [ofReal_re] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [show 2 * (γ + t)⁻¹ = ((γ + t) / 2)⁻¹ by field_simp]
  exact inv_anti₀ (by linarith) (by linarith)

/-- **Localized `L²` decay of the inverse** (Combes–Thomas in `L²`). Under the hypotheses of
`Matrix.norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le`, if `D ≤ d(z, z')` whenever
`g z ≠ 0` and `f z' ≠ 0`, then
`‖⟨g, (A + t)⁻¹ f⟩‖ ≤ (γ + Re t - ε K / (δ - ε))⁻¹ e^{-ε D} ‖g‖ ‖f‖`. -/
theorem norm_star_dotProduct_inv_add_smul_one_mulVec_le_of_weightedSchurNorm_le
    {A : Matrix ι ι 𝕜} {γ δ ε D : ℝ} {K : ℝ≥0}
    (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef)
    (hK : weightedSchurNorm (expWeight δ dist) A ≤ K) (hε : 0 ≤ ε) (hεδ : ε < δ) {t : 𝕜}
    (ht : ε * K / (δ - ε) < γ + re t) {f g : ι → 𝕜}
    (hD : ∀ z z', g z ≠ 0 → f z' ≠ 0 → D ≤ dist z z') :
    ‖star g ⬝ᵥ ((A + t • 1)⁻¹ *ᵥ f)‖ ≤ (γ + re t - ε * K / (δ - ε))⁻¹ * Real.exp (-(ε * D)) *
      (Real.sqrt (re (star g ⬝ᵥ g)) * Real.sqrt (re (star f ⬝ᵥ f))) := by
  have hR0 : 0 ≤ ε * K / (δ - ε) := div_nonneg (by positivity) (by linarith)
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hf0
  set S : Set ι := {z | f z ≠ 0}
  refine (norm_star_dotProduct_inv_mulVec_le_of_exp_conj
    (isUnit_add_smul_one_of_posSemidef hA (by linarith)) (c := γ + re t - ε * K / (δ - ε))
    (by linarith) (a := fun z ↦ ε * Metric.infDist z S) (fun v ↦ ?_) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_)).trans_eq (by ring)
  · refine le_of_eq_of_le (by ring) (add_re_mul_re_dotProduct_le_of_exp_conj
      (c := γ - ε * K / (δ - ε)) (fun v ↦ ?_) t v)
    exact mul_re_dotProduct_le_re_dotProduct_exp_conj_mulVec
      (mul_re_dotProduct_le_re_dotProduct_mulVec hA) hK hε hεδ
      (abs_mul_infDist_sub_mul_infDist_le hε S) v
  · simp only [Metric.infDist_zero_of_mem (show z ∈ S from hz), mul_zero]
  · exact mul_le_mul_of_nonneg_left
      ((Metric.le_infDist ⟨z₀, hz₀⟩).2 fun z' hz' ↦ hD z z' hz hz') hε

/-! ### Hermitian matrices: a second-order conjugation error -/

/-- **Conjugating a Hermitian matrix by a Lipschitz exponential costs at second order.** If `A` is
Hermitian, `|a x - a y| ≤ ε d(x, y)` and `∑_y (cosh (ε d(x, y)) - 1) ‖A x y‖ ≤ s` for every `x`,
then `Re ⟨v, A v⟩ - s ‖v‖² ≤ Re ⟨v, exp a · A · exp (-a) v⟩`: the Hermitian part of the
conjugate is `cosh (a x - a y) A x y`. -/
theorem re_dotProduct_mulVec_sub_le_re_dotProduct_exp_conj_mulVec_of_isHermitian
    {A : Matrix ι ι 𝕜} (hH : A.IsHermitian) {ε s : ℝ}
    (hs : ∀ x, ∑ y, (Real.cosh (ε * dist x y) - 1) * ‖A x y‖ ≤ s) {a : ι → ℝ}
    (ha : ∀ x y, |a x - a y| ≤ ε * dist x y) (v : ι → 𝕜) :
    re (star v ⬝ᵥ (A *ᵥ v)) - s * re (star v ⬝ᵥ v) ≤
      re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))) *ᵥ v)) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨x₀⟩⟩
  · simp [dotProduct]
  have hs0 : 0 ≤ s := (sum_nonneg fun y _ ↦ mul_nonneg (by
    linarith [Real.one_le_cosh (ε * dist x₀ y)]) (norm_nonneg _)).trans (hs x₀)
  set M := diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A * diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))
  set D : Matrix ι ι 𝕜 := of fun x y ↦ ((Real.cosh (a x - a y) - 1 : ℝ) : 𝕜) * A x y
  have hMH : M + Mᴴ = (2 : 𝕜) • (A + D) := by
    ext x y
    have key : Real.exp (a x) * Real.exp (-a y) + Real.exp (a y) * Real.exp (-a x) =
        2 * (1 + (Real.cosh (a x - a y) - 1)) := by
      rw [Real.cosh_eq, neg_sub, ← Real.exp_add, ← Real.exp_add, ← sub_eq_add_neg,
        ← sub_eq_add_neg]
      ring
    have hk := congrArg (fun r : ℝ ↦ (r : 𝕜) * A x y) key
    simp only [M, D, Matrix.add_apply, conjTranspose_apply, mul_diagonal, diagonal_mul,
      Matrix.smul_apply, of_apply, smul_eq_mul, star_mul', RCLike.star_def, conj_ofReal]
    rw [← RCLike.star_def, hH.apply x y]
    push_cast at hk ⊢
    linear_combination hk
  have hre : re (star v ⬝ᵥ (M *ᵥ v)) = re (star v ⬝ᵥ (A *ᵥ v)) + re (star v ⬝ᵥ (D *ᵥ v)) := by
    have hstar : star v ⬝ᵥ (Mᴴ *ᵥ v) = star (star v ⬝ᵥ (M *ᵥ v)) := by
      rw [dotProduct_mulVec, ← star_mulVec, star_dotProduct]
    have h2 : 2 * re (star v ⬝ᵥ (M *ᵥ v)) = re (star v ⬝ᵥ ((M + Mᴴ) *ᵥ v)) := by
      rw [add_mulVec, dotProduct_add, map_add, hstar, RCLike.star_def, conj_re]
      ring
    rw [hMH, smul_mulVec, dotProduct_smul, smul_eq_mul, add_mulVec, dotProduct_add,
      show (2 : 𝕜) = ((2 : ℝ) : 𝕜) by norm_cast, re_ofReal_mul, map_add] at h2
    linarith
  have hDle : ∀ x y, ‖D x y‖ ≤ (Real.cosh (ε * dist x y) - 1) * ‖A x y‖ := fun x y ↦ by
    simp only [D, of_apply, norm_mul, norm_ofReal]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [abs_of_nonneg (by linarith [Real.one_le_cosh (a x - a y)])]
    have : Real.cosh (a x - a y) ≤ Real.cosh (ε * dist x y) :=
      Real.cosh_le_cosh.2 ((ha x y).trans (le_abs_self _))
    linarith
  have hrow : ∀ x, ∑ y, ‖D x y‖ ≤ s := fun x ↦ (sum_le_sum fun y _ ↦ hDle x y).trans (hs x)
  have hcol : ∀ y, ∑ x, ‖D x y‖ ≤ s := fun y ↦ by
    refine (sum_le_sum fun x _ ↦ hDle x y).trans (le_of_eq_of_le ?_ (hs y))
    refine sum_congr rfl fun x _ ↦ ?_
    rw [dist_comm, ← hH.apply y x, norm_star]
  have hS := norm_star_dotProduct_mulVec_le_of_row_col_sum_le hs0 hrow hcol v
  rw [Real.sqrt_mul_self hs0, ← re_star_dotProduct_self] at hS
  have h2 := neg_le_of_abs_le ((abs_re_le_norm (star v ⬝ᵥ (D *ᵥ v))).trans hS)
  rw [hre]
  linarith

/-- **Conjugating a Hermitian matrix by a Lipschitz exponential keeps the lower bound up to the
second-order error**: if moreover `γ ‖v‖² ≤ Re ⟨v, A v⟩`, then `exp a · A · exp (-a)` has the
lower bound `γ - s`. -/
theorem mul_re_dotProduct_le_re_dotProduct_exp_conj_mulVec_of_isHermitian {A : Matrix ι ι 𝕜}
    (hH : A.IsHermitian) {γ ε s : ℝ} (hA : ∀ v, γ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (hs : ∀ x, ∑ y, (Real.cosh (ε * dist x y) - 1) * ‖A x y‖ ≤ s) {a : ι → ℝ}
    (ha : ∀ x y, |a x - a y| ≤ ε * dist x y) (v : ι → 𝕜) :
    (γ - s) * re (star v ⬝ᵥ v) ≤
      re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))) *ᵥ v)) := by
  have h := re_dotProduct_mulVec_sub_le_re_dotProduct_exp_conj_mulVec_of_isHermitian hH hs ha v
  rw [sub_mul]
  linarith [hA v]

omit [DecidableEq ι] in
/-- **The second-order error of a Gram matrix.** If the support of every row of `D` has
diameter at most `r`, the rows of `D` have `ℓ¹` norms at most `α` and its columns at most `β`,
then `∑_y (cosh (ε d(x, y)) - 1) ‖(Dᴴ D) x y‖ ≤ (cosh (ε r) - 1) α β`. -/
theorem sum_cosh_sub_one_mul_norm_conjTranspose_mul_self_apply_le {κ : Type*} [Fintype κ]
    {D : Matrix κ ι 𝕜} {ε r α β : ℝ} (hε : 0 ≤ ε)
    (hr : ∀ b x y, D b x ≠ 0 → D b y ≠ 0 → dist x y ≤ r) (hα : ∀ b, ∑ y, ‖D b y‖ ≤ α)
    (hα0 : 0 ≤ α) (hβ : ∀ x, ∑ b, ‖D b x‖ ≤ β) (x : ι) :
    ∑ y, (Real.cosh (ε * dist x y) - 1) * ‖(Dᴴ * D) x y‖ ≤
      (Real.cosh (ε * r) - 1) * α * β := by
  have hw : ∀ y, 0 ≤ Real.cosh (ε * dist x y) - 1 := fun y ↦ by
    linarith [Real.one_le_cosh (ε * dist x y)]
  have hcr : ∀ b y, D b x ≠ 0 → (Real.cosh (ε * dist x y) - 1) * ‖D b y‖ ≤
      (Real.cosh (ε * r) - 1) * ‖D b y‖ := fun b y hbx ↦ by
    by_cases hby : D b y = 0
    · simp [hby]
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hd := hr b x y hbx hby
      have h0 : 0 ≤ ε * dist x y := mul_nonneg hε dist_nonneg
      have : Real.cosh (ε * dist x y) ≤ Real.cosh (ε * r) :=
        Real.cosh_le_cosh.2 (by
          rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans (mul_le_mul_of_nonneg_left hd hε))]
          exact mul_le_mul_of_nonneg_left hd hε)
      linarith
  have hc0 : 0 ≤ Real.cosh (ε * r) - 1 := by linarith [Real.one_le_cosh (ε * r)]
  calc ∑ y, (Real.cosh (ε * dist x y) - 1) * ‖(Dᴴ * D) x y‖
      ≤ ∑ y, (Real.cosh (ε * dist x y) - 1) * ∑ b, ‖D b x‖ * ‖D b y‖ := by
        refine sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (hw y)
        rw [Matrix.mul_apply]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine sum_congr rfl fun b _ ↦ ?_
        rw [conjTranspose_apply, norm_mul, norm_star]
    _ = ∑ b, ‖D b x‖ * ∑ y, (Real.cosh (ε * dist x y) - 1) * ‖D b y‖ := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun b _ ↦ sum_congr rfl fun y _ ↦ by ring
    _ ≤ ∑ b, ‖D b x‖ * ((Real.cosh (ε * r) - 1) * α) := by
        refine sum_le_sum fun b _ ↦ ?_
        by_cases hbx : D b x = 0
        · simp [hbx]
        · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc ∑ y, (Real.cosh (ε * dist x y) - 1) * ‖D b y‖
              ≤ ∑ y, (Real.cosh (ε * r) - 1) * ‖D b y‖ := sum_le_sum fun y _ ↦ hcr b y hbx
            _ = (Real.cosh (ε * r) - 1) * ∑ y, ‖D b y‖ := (mul_sum _ _ _).symm
            _ ≤ (Real.cosh (ε * r) - 1) * α := mul_le_mul_of_nonneg_left (hα b) hc0
    _ = (Real.cosh (ε * r) - 1) * α * ∑ b, ‖D b x‖ := by
        rw [← sum_mul, mul_comm]
    _ ≤ (Real.cosh (ε * r) - 1) * α * β := mul_le_mul_of_nonneg_left (hβ x) (by positivity)

/-- **The Combes–Thomas estimate for Hermitian matrices**, with a second-order error. If `A` is
Hermitian with `γ ‖v‖² ≤ Re ⟨v, A v⟩`, `ε ≥ 0`,
`∑_y (cosh (ε d(x, y)) - 1) ‖A x y‖ ≤ s` for every `x` and `s < γ + Re t`, then
`‖(A + t)⁻¹ x y‖ ≤ (γ + Re t - s)⁻¹ exp (-ε d(x, y))`. For a nearest-neighbour Laplacian of
hopping `h` the error is `s = 2d h (cosh ε - 1)`, so `ε ∼ h^{-1/2}` keeps it bounded. -/
theorem norm_inv_add_smul_one_apply_le_of_isHermitian {A : Matrix ι ι 𝕜} (hH : A.IsHermitian)
    {γ ε s : ℝ} (hA : ∀ v, γ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v))) (hε : 0 ≤ ε)
    (hs : ∀ x, ∑ y, (Real.cosh (ε * dist x y) - 1) * ‖A x y‖ ≤ s) {t : 𝕜}
    (ht : s < γ + re t) (x y : ι) :
    ‖(A + t • 1)⁻¹ x y‖ ≤ (γ + re t - s)⁻¹ * Real.exp (-(ε * dist x y)) := by
  have hs0 : 0 ≤ s := (sum_nonneg fun y _ ↦ mul_nonneg (by
    linarith [Real.one_le_cosh (ε * dist x y)]) (norm_nonneg _)).trans (hs x)
  refine norm_inv_apply_le_of_exp_conj
    (isUnit_add_smul_one_of_mul_re_dotProduct_le hA (by linarith))
    (c := γ + re t - s) (by linarith) y (fun v ↦ ?_) x
  refine le_of_eq_of_le (by ring) (add_re_mul_re_dotProduct_le_of_exp_conj (c := γ - s)
    (fun v ↦ ?_) t v)
  exact mul_re_dotProduct_le_re_dotProduct_exp_conj_mulVec_of_isHermitian hH hA hs
    (abs_mul_dist_sub_mul_dist_le hε · · y) v

/-- **Localized `L²` decay for Hermitian matrices** (Combes–Thomas in `L²`, second order). Under
the hypotheses of `Matrix.norm_inv_add_smul_one_apply_le_of_isHermitian`, if `D ≤ d(z, z')`
whenever `g z ≠ 0` and `f z' ≠ 0`, then `‖⟨g, (A + t)⁻¹ f⟩‖ ≤ (γ + Re t - s)⁻¹ e^{-ε D} ‖g‖ ‖f‖`.
The bound involves neither the number of indices nor the size of the entries of `A`. -/
theorem norm_star_dotProduct_inv_add_smul_one_mulVec_le_of_isHermitian {A : Matrix ι ι 𝕜}
    (hH : A.IsHermitian) {γ ε s D : ℝ}
    (hA : ∀ v, γ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (hε : 0 ≤ ε) (hs : ∀ x, ∑ y, (Real.cosh (ε * dist x y) - 1) * ‖A x y‖ ≤ s) {t : 𝕜}
    (ht : s < γ + re t) {f g : ι → 𝕜} (hD : ∀ z z', g z ≠ 0 → f z' ≠ 0 → D ≤ dist z z') :
    ‖star g ⬝ᵥ ((A + t • 1)⁻¹ *ᵥ f)‖ ≤ (γ + re t - s)⁻¹ * Real.exp (-(ε * D)) *
      (Real.sqrt (re (star g ⬝ᵥ g)) * Real.sqrt (re (star f ⬝ᵥ f))) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hf0
  have hs0 : 0 ≤ s := (sum_nonneg fun y _ ↦ mul_nonneg (by
    linarith [Real.one_le_cosh (ε * dist z₀ y)]) (norm_nonneg _)).trans (hs z₀)
  set S : Set ι := {z | f z ≠ 0}
  refine (norm_star_dotProduct_inv_mulVec_le_of_exp_conj
    (isUnit_add_smul_one_of_mul_re_dotProduct_le hA (by linarith)) (c := γ + re t - s)
    (by linarith) (a := fun z ↦ ε * Metric.infDist z S) (fun v ↦ ?_) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_)).trans_eq (by ring)
  · refine le_of_eq_of_le (by ring) (add_re_mul_re_dotProduct_le_of_exp_conj (c := γ - s)
      (fun v ↦ ?_) t v)
    exact mul_re_dotProduct_le_re_dotProduct_exp_conj_mulVec_of_isHermitian hH hA hs
      (abs_mul_infDist_sub_mul_infDist_le hε S) v
  · simp only [Metric.infDist_zero_of_mem (show z ∈ S from hz), mul_zero]
  · exact mul_le_mul_of_nonneg_left
      ((Metric.le_infDist ⟨z₀, hz₀⟩).2 fun z' hz' ↦ hD z z' hz hz') hε

/-! ### Restriction to a subset -/

/-- **Restriction keeps the Combes–Thomas bound.** For an injective `e : ι' → ι`, the submatrix
`A.submatrix e e` satisfies the bound of
`Matrix.norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le` with the same constants, in the
distance `d(e a, e b)`. -/
theorem norm_inv_submatrix_add_smul_one_apply_le [Fintype ι'] [DecidableEq ι'] {e : ι' → ι}
    (he : Function.Injective e) {A : Matrix ι ι 𝕜} {γ δ ε : ℝ} {K : ℝ≥0}
    (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef)
    (hK : weightedSchurNorm (expWeight δ dist) A ≤ K) (hε : 0 ≤ ε) (hεδ : ε < δ) {t : 𝕜}
    (ht : ε * K / (δ - ε) < γ + re t) (a b : ι') :
    ‖(A.submatrix e e + t • 1)⁻¹ a b‖ ≤
      (γ + re t - ε * K / (δ - ε))⁻¹ * Real.exp (-(ε * dist (e a) (e b))) := by
  let _ : PseudoMetricSpace ι' := PseudoMetricSpace.induced e inferInstance
  have hAe := posSemidef_submatrix_add_conjTranspose_sub hA he
  have hKe : weightedSchurNorm (expWeight δ dist) (A.submatrix e e) ≤ K :=
    (weightedSchurNorm_submatrix_le (w := expWeight δ dist) A he he).trans hK
  exact norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le hAe hKe hε hεδ ht a b

/-! ### Summation of chains with exponential tails -/

omit [DecidableEq ι] in
/-- **Summation of three-factor chains with exponential tails.** Let `D ≥ 0` be `1`-Lipschitz,
`q ≥ 0` with `∑_w q z w exp (ε (d(z, w) + D z + D w)) ≤ K` for every `z`, and
`∑_z exp (-(ε / 2) d(x, z)) ≤ κ` for every `x`. Then for `ε ≥ 0`
`∑_{z, w} exp (-ε d(x, z)) q z w exp (-ε d(w, x')) ≤ K κ exp (-(ε / 4) (d(x, x') + D x + D x'))`. -/
theorem sum_exp_mul_mul_exp_le {ε K κ : ℝ} (hε : 0 ≤ ε) {D : ι → ℝ} (hD0 : ∀ x, 0 ≤ D x)
    (hD : LipschitzWith 1 D) {q : ι → ι → ℝ} (hq0 : ∀ z w, 0 ≤ q z w)
    (hq : ∀ z, ∑ w, q z w * Real.exp (ε * (dist z w + D z + D w)) ≤ K)
    (hκ : ∀ x : ι, ∑ z, Real.exp (-(ε / 2 * dist x z)) ≤ κ) (x x' : ι) :
    ∑ z, ∑ w, Real.exp (-(ε * dist x z)) * q z w * Real.exp (-(ε * dist w x')) ≤
      K * κ * Real.exp (-(ε / 4 * (dist x x' + D x + D x'))) := by
  have hDl : ∀ y z, D y ≤ dist y z + D z := fun y z ↦ by
    have := hD.dist_le_mul y z
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
    linarith [le_abs_self (D y - D z)]
  set T := dist x x' + D x + D x'
  have hpt : ∀ z w, Real.exp (-(ε * dist x z)) * q z w * Real.exp (-(ε * dist w x')) ≤
      Real.exp (-(ε / 4 * T)) * (Real.exp (-(ε / 2 * dist x z)) *
        (q z w * Real.exp (ε * (dist z w + D z + D w)))) := fun z w ↦ by
    have hT : T ≤ 2 * (dist x z + dist z w + D z + D w + dist w x') := by
      have h1 := dist_triangle4 x z w x'
      have h2 := hDl x z
      have h3 := hDl x' w
      rw [dist_comm x' w] at h3
      linarith [hD0 z, hD0 w, dist_nonneg (x := z) (y := w)]
    have hkey : ε / 4 * T + ε / 2 * dist x z ≤
        ε * (dist x z + dist z w + D z + D w + dist w x') := by
      have hS : dist x z ≤ dist x z + dist z w + D z + D w + dist w x' := by
        linarith [hD0 z, hD0 w, dist_nonneg (x := z) (y := w), dist_nonneg (x := w) (y := x')]
      nlinarith [mul_le_mul_of_nonneg_left hT hε, mul_le_mul_of_nonneg_left hS hε]
    calc Real.exp (-(ε * dist x z)) * q z w * Real.exp (-(ε * dist w x'))
        = q z w * Real.exp (-(ε * dist x z) + -(ε * dist w x')) := by
          rw [Real.exp_add]; ring
      _ ≤ q z w * Real.exp (-(ε / 4 * T) + (-(ε / 2 * dist x z) +
            ε * (dist z w + D z + D w))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (hq0 z w)
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
  calc ∑ z, ∑ w, Real.exp (-(ε * dist x z)) * q z w * Real.exp (-(ε * dist w x'))
      ≤ ∑ z, ∑ w, Real.exp (-(ε / 4 * T)) * (Real.exp (-(ε / 2 * dist x z)) *
          (q z w * Real.exp (ε * (dist z w + D z + D w)))) :=
        sum_le_sum fun z _ ↦ sum_le_sum fun w _ ↦ hpt z w
    _ = Real.exp (-(ε / 4 * T)) * ∑ z, Real.exp (-(ε / 2 * dist x z)) *
          ∑ w, q z w * Real.exp (ε * (dist z w + D z + D w)) := by
        simp only [mul_sum]
    _ ≤ Real.exp (-(ε / 4 * T)) * ∑ z, Real.exp (-(ε / 2 * dist x z)) * K := by
        gcongr with z _
        exact hq z
    _ = Real.exp (-(ε / 4 * T)) * (K * ∑ z, Real.exp (-(ε / 2 * dist x z))) := by
        rw [← sum_mul, mul_comm (∑ z, _) K]
    _ ≤ Real.exp (-(ε / 4 * T)) * (K * κ) := by
        have hK : 0 ≤ K := (sum_nonneg fun w _ ↦ mul_nonneg (hq0 x w)
          (Real.exp_pos _).le).trans (hq x)
        gcongr
        exact hκ x
    _ = K * κ * Real.exp (-(ε / 4 * T)) := by ring

/-! ### The domain difference -/

omit [PseudoMetricSpace ι] in
/-- **The geometric resolvent identity.** For `s : Finset ι`, `B` invertible and its restriction
`B_s` to `s` invertible, for `x, x' ∈ s`:
`B_s⁻¹ x x' = B⁻¹ x x' + ∑_{z ∉ s} ∑_{u ∈ s} B⁻¹ x z B z u B_s⁻¹ u x'`. -/
theorem inv_submatrix_apply_eq {B : Matrix ι ι 𝕜} (s : Finset ι) (hB : IsUnit B)
    (hBs : IsUnit (B.submatrix (↑) (↑) : Matrix s s 𝕜)) (x x' : s) :
    (B.submatrix (↑) (↑) : Matrix s s 𝕜)⁻¹ x x' = B⁻¹ x x' +
      ∑ z ∈ sᶜ, ∑ u : s, B⁻¹ x z * B z u * (B.submatrix (↑) (↑) : Matrix s s 𝕜)⁻¹ u x' := by
  set Bs : Matrix s s 𝕜 := B.submatrix (↑) (↑) with hBs_def
  set H := Bs⁻¹
  set G := B⁻¹
  have hGB : G * B = 1 := nonsing_inv_mul B ((isUnit_iff_isUnit_det B).1 hB)
  have hBH : Bs * H = 1 := mul_nonsing_inv Bs ((isUnit_iff_isUnit_det Bs).1 hBs)
  have hrow : ∀ z : ι, ∀ w : s, ∑ y, G z y * B y w = if z = (w : ι) then 1 else 0 := by
    intro z w
    have := congrFun (congrFun hGB z) w
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have hcol : ∀ z w : s, ∑ u : s, B z u * H u w = if z = w then 1 else 0 := by
    intro z w
    have := congrFun (congrFun hBH z) w
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa only [hBs_def, submatrix_apply] using this
  calc H x x' = ∑ w : s, (if (x : ι) = (w : ι) then 1 else 0) * H w x' := by
        simp only [Subtype.coe_inj, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    _ = ∑ w : s, (∑ y, G x y * B y w) * H w x' := by simp only [hrow]
    _ = ∑ y, G x y * ∑ w : s, B y w * H w x' := by
        simp only [sum_mul, mul_sum, mul_assoc]
        exact sum_comm
    _ = ∑ y ∈ s, G x y * ∑ w : s, B y w * H w x' +
          ∑ y ∈ sᶜ, G x y * ∑ w : s, B y w * H w x' := (sum_add_sum_compl s _).symm
    _ = G x x' + ∑ z ∈ sᶜ, ∑ u : s, G x z * B z u * H u x' := by
        congr 1
        · rw [← sum_coe_sort s]
          simp only [hcol]
          simp
        · simp only [mul_sum, mul_assoc]

/-- **The domain difference of inverses.** If the Hermitian part of `A` is at least `γ`, the
weighted Schur norm of `A` for `exp (δ d)` is at most `K`, `0 ≤ 2 ε ≤ δ`, `0 < δ`,
`ε K / (δ - ε) < γ + Re t` and `∑_z exp (-(ε / 2) d(x, z)) ≤ κ` for every `x`, then for
`s : Finset ι` and `x, x' ∈ s` the inverses of `A + t` restricted to `s` and on `ι` differ by at
most `C² K κ exp (-(ε / 4) (d(x, x') + d(x, sᶜ) + d(x', sᶜ)))`, `C = (γ + Re t - ε K / (δ - ε))⁻¹`.
-/
theorem norm_inv_submatrix_apply_sub_inv_apply_le {A : Matrix ι ι 𝕜} {γ δ ε κ : ℝ} {K : ℝ≥0}
    (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef)
    (hK : weightedSchurNorm (expWeight δ dist) A ≤ K) (hε : 0 ≤ ε) (hεδ : 2 * ε ≤ δ)
    (hδ : 0 < δ) {t : 𝕜} (ht : ε * K / (δ - ε) < γ + re t)
    (hκ : ∀ x : ι, ∑ z, Real.exp (-(ε / 2 * dist x z)) ≤ κ) (s : Finset ι) (x x' : s) :
    ‖((A.submatrix (↑) (↑) : Matrix s s 𝕜) + t • 1)⁻¹ x x' - (A + t • 1)⁻¹ x x'‖ ≤
      (γ + re t - ε * K / (δ - ε))⁻¹ ^ 2 * K * κ *
        Real.exp (-(ε / 4 * (dist (x : ι) x' + Metric.infDist (x : ι) (s : Set ι)ᶜ +
          Metric.infDist (x' : ι) (s : Set ι)ᶜ))) := by
  have hεδ' : ε < δ := by linarith
  have hR0 : 0 ≤ ε * K / (δ - ε) := div_nonneg (by positivity) (by linarith)
  set C := (γ + re t - ε * K / (δ - ε))⁻¹
  have hC : 0 ≤ C := inv_nonneg.2 (by linarith)
  set B := A + t • (1 : Matrix ι ι 𝕜)
  have hBs : (B.submatrix (↑) (↑) : Matrix s s 𝕜) = A.submatrix (↑) (↑) + t • 1 := by
    ext a b
    simp only [B, submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Subtype.coe_inj]
  have hBu : IsUnit B := isUnit_add_smul_one_of_posSemidef hA (by linarith)
  have hBsu : IsUnit (B.submatrix (↑) (↑) : Matrix s s 𝕜) := by
    rw [hBs]
    exact isUnit_add_smul_one_of_posSemidef
      (posSemidef_submatrix_add_conjTranspose_sub hA Subtype.val_injective) (by linarith)
  have hid := inv_submatrix_apply_eq s hBu hBsu x x'
  rw [hBs] at hid
  rw [hid, add_sub_cancel_left]
  have hG : ∀ y z, ‖B⁻¹ y z‖ ≤ C * Real.exp (-(ε * dist y z)) :=
    norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le hA hK hε hεδ' ht
  have hH : ∀ u w : s, ‖((A.submatrix (↑) (↑) : Matrix s s 𝕜) + t • 1)⁻¹ u w‖ ≤
      C * Real.exp (-(ε * dist (u : ι) w)) :=
    norm_inv_submatrix_add_smul_one_apply_le Subtype.val_injective hA hK hε hεδ' ht
  set D : ι → ℝ := fun y ↦ Metric.infDist y (s : Set ι)ᶜ
  set q : ι → ι → ℝ := fun z w ↦ if z ∉ s ∧ w ∈ s then ‖A z w‖ else 0
  have hq0 : ∀ z w, 0 ≤ q z w := fun z w ↦ by
    simp only [q]
    split_ifs <;> positivity
  have hq : ∀ z, ∑ w, q z w * Real.exp (ε * (dist z w + D z + D w)) ≤ K := fun z ↦ by
    by_cases hz : z ∈ s
    · simp [q, hz]
    · have hDz : D z = 0 := Metric.infDist_zero_of_mem (by simpa using hz)
      have hrowK := (sum_le_weightedRowNorm (w := expWeight δ dist) (A := A) z).trans
        (weightedRowNorm_le_weightedSchurNorm.trans hK)
      rw [← NNReal.coe_le_coe, NNReal.coe_sum] at hrowK
      simp only [NNReal.coe_mul, coe_expWeight, coe_nnNorm] at hrowK
      refine le_trans (sum_le_sum fun w _ ↦ ?_) hrowK
      simp only [q, hz, not_false_eq_true, true_and]
      split_ifs with hw
      · rw [mul_comm]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        have hDw : D w ≤ dist z w := by
          rw [dist_comm]
          exact Metric.infDist_le_dist_of_mem (by simpa using hz)
        rw [hDz]
        nlinarith [mul_le_mul_of_nonneg_left hDw hε,
          mul_le_mul_of_nonneg_right hεδ (dist_nonneg (x := z) (y := w))]
      · rw [zero_mul]
        positivity
  have hsum := sum_exp_mul_mul_exp_le hε (fun y ↦ Metric.infDist_nonneg)
    (Metric.lipschitz_infDist_pt _) hq0 hq hκ x x'
  calc ‖∑ z ∈ sᶜ, ∑ u : s, B⁻¹ x z * B z u *
        ((A.submatrix (↑) (↑) : Matrix s s 𝕜) + t • 1)⁻¹ u x'‖
      ≤ ∑ z ∈ sᶜ, ∑ u : s, C * Real.exp (-(ε * dist (x : ι) z)) * ‖A z u‖ *
          (C * Real.exp (-(ε * dist (u : ι) x'))) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun z hz ↦ ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun u _ ↦ ?_)
        have hzu : B z u = A z u := by
          have hne : z ≠ (u : ι) := fun h ↦ (mem_compl.1 hz) (h ▸ u.2)
          simp [B, one_apply_ne hne]
        rw [hzu, norm_mul, norm_mul]
        gcongr
        exacts [hG _ _, hH _ _]
    _ = C ^ 2 * ∑ z, ∑ w, Real.exp (-(ε * dist (x : ι) z)) * q z w *
          Real.exp (-(ε * dist w x')) := by
        rw [mul_sum, ← sum_compl_add_sum s]
        have hin : ∑ z ∈ s, C ^ 2 * ∑ w, Real.exp (-(ε * dist (x : ι) z)) * q z w *
            Real.exp (-(ε * dist w x')) = 0 :=
          sum_eq_zero fun z hz ↦ by simp [q, hz]
        rw [hin, add_zero]
        refine sum_congr rfl fun z hz ↦ ?_
        have hz' : z ∉ s := mem_compl.1 hz
        rw [mul_sum, ← sum_compl_add_sum s, ← sum_coe_sort s]
        have hout : ∑ w ∈ sᶜ, C ^ 2 * (Real.exp (-(ε * dist (x : ι) z)) * q z w *
            Real.exp (-(ε * dist w x'))) = 0 :=
          sum_eq_zero fun w hw ↦ by simp [q, mem_compl.1 hw]
        rw [hout, zero_add]
        refine sum_congr rfl fun u _ ↦ ?_
        simp only [q, hz', u.2, not_false_eq_true, and_self, ite_true]
        ring
    _ ≤ C ^ 2 * (K * κ * Real.exp (-(ε / 4 * (dist (x : ι) x' + D x + D x')))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-! ### Perturbations localized near a set -/

/-- **A perturbation localized near a set changes the inverse only near it.** Let the Hermitian
parts of `A` and `A + B` be at least `γ` and `γ'`, their weighted Schur norms for `exp (δ d)` at
most `K` and `K'`, and let `D ≥ 0` be `1`-Lipschitz with
`‖B‖_{exp (ε (d(z, w) + D z + D w)), row} ≤ K_B`. If `0 ≤ ε < δ`, `ε K / (δ - ε) < γ + Re t`,
`ε K' / (δ - ε) < γ' + Re t` and `∑_z exp (-(ε / 2) d(x, z)) ≤ κ` for every `x`, then
`‖(A + B + t)⁻¹ x x' - (A + t)⁻¹ x x'‖ ≤ C C' K_B κ exp (-(ε / 4) (d(x, x') + D x + D x'))` with
`C = (γ + Re t - ε K / (δ - ε))⁻¹` and `C' = (γ' + Re t - ε K' / (δ - ε))⁻¹`. -/
theorem norm_inv_add_add_smul_one_apply_sub_le {A B : Matrix ι ι 𝕜} {γ γ' δ ε κ : ℝ}
    {K K' KB : ℝ≥0} (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef)
    (hAB : (A + B + (A + B)ᴴ - ((2 * γ' : ℝ) : 𝕜) • 1).PosSemidef)
    (hK : weightedSchurNorm (expWeight δ dist) A ≤ K)
    (hK' : weightedSchurNorm (expWeight δ dist) (A + B) ≤ K') {D : ι → ℝ} (hD0 : ∀ x, 0 ≤ D x)
    (hD : LipschitzWith 1 D)
    (hB : weightedRowNorm (expWeight ε fun z w ↦ dist z w + D z + D w) B ≤ KB) (hε : 0 ≤ ε)
    (hεδ : ε < δ) {t : 𝕜} (ht : ε * K / (δ - ε) < γ + re t)
    (ht' : ε * K' / (δ - ε) < γ' + re t) (hκ : ∀ x : ι, ∑ z, Real.exp (-(ε / 2 * dist x z)) ≤ κ)
    (x x' : ι) :
    ‖(A + B + t • 1)⁻¹ x x' - (A + t • 1)⁻¹ x x'‖ ≤
      (γ + re t - ε * K / (δ - ε))⁻¹ * (γ' + re t - ε * K' / (δ - ε))⁻¹ * KB * κ *
        Real.exp (-(ε / 4 * (dist x x' + D x + D x'))) := by
  have hR0 : 0 ≤ ε * K / (δ - ε) := div_nonneg (by positivity) (by linarith)
  have hR0' : 0 ≤ ε * K' / (δ - ε) := div_nonneg (by positivity) (by linarith)
  set C := (γ + re t - ε * K / (δ - ε))⁻¹
  set C' := (γ' + re t - ε * K' / (δ - ε))⁻¹
  have hC : 0 ≤ C := inv_nonneg.2 (by linarith)
  have hC' : 0 ≤ C' := inv_nonneg.2 (by linarith)
  set M := A + t • (1 : Matrix ι ι 𝕜)
  set M' := A + B + t • (1 : Matrix ι ι 𝕜)
  have hMu : IsUnit M := isUnit_add_smul_one_of_posSemidef hA (by linarith)
  have hM'u : IsUnit M' := isUnit_add_smul_one_of_posSemidef hAB (by linarith)
  have hid : M'⁻¹ - M⁻¹ = -(M⁻¹ * B * M'⁻¹) := by
    have e : B = M' - M := by simp only [M, M']; abel
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_nonsing_inv_cancel_right _ _
      ((isUnit_iff_isUnit_det _).1 hM'u), Matrix.nonsing_inv_mul _
      ((isUnit_iff_isUnit_det _).1 hMu), Matrix.one_mul]
    abel
  have hG : ∀ y z, ‖M⁻¹ y z‖ ≤ C * Real.exp (-(ε * dist y z)) :=
    norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le hA hK hε hεδ ht
  have hG' : ∀ y z, ‖M'⁻¹ y z‖ ≤ C' * Real.exp (-(ε * dist y z)) :=
    norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le hAB hK' hε hεδ ht'
  have hq : ∀ z, ∑ w, ‖B z w‖ * Real.exp (ε * (dist z w + D z + D w)) ≤ KB := fun z ↦ by
    have h := (sum_le_weightedRowNorm (w := expWeight ε fun z w ↦ dist z w + D z + D w)
      (A := B) z).trans hB
    rw [← NNReal.coe_le_coe, NNReal.coe_sum] at h
    simpa [mul_comm] using h
  have hsum := sum_exp_mul_mul_exp_le hε hD0 hD (fun z w ↦ norm_nonneg (B z w)) hq hκ x x'
  rw [show (A + B + t • 1)⁻¹ x x' - (A + t • 1)⁻¹ x x' = (M'⁻¹ - M⁻¹) x x' from rfl, hid,
    Matrix.neg_apply, norm_neg, Matrix.mul_apply]
  calc ‖∑ w, (M⁻¹ * B) x w * M'⁻¹ w x'‖
      ≤ ∑ z, ∑ w, C * Real.exp (-(ε * dist x z)) * ‖B z w‖ *
          (C' * Real.exp (-(ε * dist w x'))) := by
        simp only [Matrix.mul_apply, sum_mul]
        rw [sum_comm]
        refine (norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun w _ ↦ ?_)
        rw [norm_mul, norm_mul]
        gcongr
        exacts [hG _ _, hG' _ _]
    _ = C * C' * ∑ z, ∑ w, Real.exp (-(ε * dist x z)) * ‖B z w‖ *
          Real.exp (-(ε * dist w x')) := by
        simp only [mul_sum]
        refine sum_congr rfl fun z _ ↦ sum_congr rfl fun w _ ↦ ?_
        ring
    _ ≤ C * C' * (KB * κ * Real.exp (-(ε / 4 * (dist x x' + D x + D x')))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- **A perturbation localized near a set, restricted to a subset.** Under the hypotheses of
`Matrix.norm_inv_add_add_smul_one_apply_sub_le`, for an injective `e : ι' → ι` the inverses of the
restrictions `A.submatrix e e + B.submatrix e e + t` and `A.submatrix e e + t` differ by at most
`C C' K_B κ exp (-(ε / 4) (d(e a, e a') + D (e a) + D (e a')))`. -/
theorem norm_inv_submatrix_add_add_smul_one_apply_sub_le [Fintype ι'] [DecidableEq ι']
    {e : ι' → ι} (he : Function.Injective e) {A B : Matrix ι ι 𝕜} {γ γ' δ ε κ : ℝ}
    {K K' KB : ℝ≥0} (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef)
    (hAB : (A + B + (A + B)ᴴ - ((2 * γ' : ℝ) : 𝕜) • 1).PosSemidef)
    (hK : weightedSchurNorm (expWeight δ dist) A ≤ K)
    (hK' : weightedSchurNorm (expWeight δ dist) (A + B) ≤ K') {D : ι → ℝ} (hD0 : ∀ x, 0 ≤ D x)
    (hD : LipschitzWith 1 D)
    (hB : weightedRowNorm (expWeight ε fun z w ↦ dist z w + D z + D w) B ≤ KB) (hε : 0 ≤ ε)
    (hεδ : ε < δ) {t : 𝕜} (ht : ε * K / (δ - ε) < γ + re t)
    (ht' : ε * K' / (δ - ε) < γ' + re t)
    (hκ : ∀ x : ι, ∑ z, Real.exp (-(ε / 2 * dist x z)) ≤ κ) (a a' : ι') :
    ‖(A.submatrix e e + B.submatrix e e + t • 1)⁻¹ a a' - (A.submatrix e e + t • 1)⁻¹ a a'‖ ≤
      (γ + re t - ε * K / (δ - ε))⁻¹ * (γ' + re t - ε * K' / (δ - ε))⁻¹ * KB * κ *
        Real.exp (-(ε / 4 * (dist (e a) (e a') + D (e a) + D (e a')))) := by
  let _ : PseudoMetricSpace ι' := PseudoMetricSpace.induced e inferInstance
  have hsub : (A + B).submatrix e e = A.submatrix e e + B.submatrix e e := rfl
  have hDe : LipschitzWith 1 (D ∘ e) := LipschitzWith.of_dist_le_mul fun a b ↦ hD.dist_le_mul _ _
  have hκe : ∀ a : ι', ∑ z : ι', Real.exp (-(ε / 2 * dist (e a) (e z))) ≤ κ := fun a ↦ by
    have h := tsum_comp_le_tsum_of_inj (f := fun z ↦ Real.exp (-(ε / 2 * dist (e a) z)))
      Summable.of_finite (fun z ↦ (Real.exp_pos _).le) he
    rw [tsum_fintype, tsum_fintype] at h
    exact h.trans (hκ (e a))
  exact norm_inv_add_add_smul_one_apply_sub_le (posSemidef_submatrix_add_conjTranspose_sub hA he)
    (hsub ▸ posSemidef_submatrix_add_conjTranspose_sub hAB he)
    ((weightedSchurNorm_submatrix_le (w := expWeight δ dist) A he he).trans hK)
    (hsub ▸ (weightedSchurNorm_submatrix_le (w := expWeight δ dist) (A + B) he he).trans hK')
    (fun a ↦ hD0 (e a)) hDe
    ((weightedRowNorm_submatrix_le (w := expWeight ε fun z w ↦ dist z w + D z + D w) B e he).trans
      hB) hε hεδ ht ht' hκe a a'

/-! ### Kernels with exponential decay -/

/-- **Composition of exponentially decaying kernels.** If `‖F i j‖ ≤ a e^{-α d(p i, q j)}` and
`‖G j k‖ ≤ b e^{-β d(q j, r k)}`, then `‖(F G) i k‖ ≤ a b κ e^{-(m / 2) d(p i, r k)}`,
`m = min α β`, `κ` a bound of the sums `∑_j e^{-(m / 2) d(p i, q j)}`. -/
theorem norm_mul_apply_le_of_exp {I J K X : Type*} [Fintype J] [PseudoMetricSpace X]
    (p : I → X) (q : J → X) (r : K → X) {F : Matrix I J 𝕜} {G : Matrix J K 𝕜}
    {a b α β κ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hF : ∀ i j, ‖F i j‖ ≤ a * Real.exp (-(α * dist (p i) (q j))))
    (hG : ∀ j k, ‖G j k‖ ≤ b * Real.exp (-(β * dist (q j) (r k))))
    (hκ : ∀ i, ∑ j, Real.exp (-(min α β / 2 * dist (p i) (q j))) ≤ κ) (i : I) (k : K) :
    ‖(F * G) i k‖ ≤ a * b * κ * Real.exp (-(min α β / 2 * dist (p i) (r k))) := by
  set m := min α β
  have hm : 0 ≤ m := le_min hα hβ
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j, ‖F i j * G j k‖ ≤ a * b * Real.exp (-(m / 2 * dist (p i) (r k))) *
      Real.exp (-(m / 2 * dist (p i) (q j))) := fun j ↦ by
    rw [norm_mul]
    have h1 := hF i j
    have h2 := hG j k
    have htri := dist_triangle (p i) (q j) (r k)
    have hd1 := dist_nonneg (x := p i) (y := q j)
    have hd2 := dist_nonneg (x := q j) (y := r k)
    have hexp : Real.exp (-(α * dist (p i) (q j))) * Real.exp (-(β * dist (q j) (r k))) ≤
        Real.exp (-(m / 2 * dist (p i) (r k))) * Real.exp (-(m / 2 * dist (p i) (q j))) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have e1 : m * dist (p i) (q j) ≤ α * dist (p i) (q j) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hd1
      have e2 : m * dist (q j) (r k) ≤ β * dist (q j) (r k) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hd2
      have e3 : m * dist (p i) (r k) ≤ m * (dist (p i) (q j) + dist (q j) (r k)) :=
        mul_le_mul_of_nonneg_left htri hm
      nlinarith
    calc ‖F i j‖ * ‖G j k‖ ≤ (a * Real.exp (-(α * dist (p i) (q j)))) *
          (b * Real.exp (-(β * dist (q j) (r k)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = a * b * (Real.exp (-(α * dist (p i) (q j))) * Real.exp (-(β * dist (q j) (r k)))) := by
          ring
      _ ≤ a * b * (Real.exp (-(m / 2 * dist (p i) (r k))) *
          Real.exp (-(m / 2 * dist (p i) (q j)))) := by gcongr
      _ = _ := by ring
  calc ∑ j, ‖F i j * G j k‖ ≤ ∑ j, a * b * Real.exp (-(m / 2 * dist (p i) (r k))) *
        Real.exp (-(m / 2 * dist (p i) (q j))) := sum_le_sum fun j _ ↦ hterm j
    _ = a * b * Real.exp (-(m / 2 * dist (p i) (r k))) *
        ∑ j, Real.exp (-(m / 2 * dist (p i) (q j))) := by rw [mul_sum]
    _ ≤ a * b * Real.exp (-(m / 2 * dist (p i) (r k))) * κ := by
        gcongr
        exact hκ i
    _ = _ := by ring

/-- **A kernel of finite range decays at every rate**: if `‖F i j‖ ≤ a`, and `F i j = 0` beyond
`d(p i, q j) > ρ`, then `‖F i j‖ ≤ a e^{δ ρ} e^{-δ d(p i, q j)}` for every `δ ≥ 0`. -/
theorem norm_apply_le_exp_of_finiteRange {I J X : Type*} [PseudoMetricSpace X] (p : I → X)
    (q : J → X) {F : Matrix I J 𝕜} {a ρ δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (hF : ∀ i j, ‖F i j‖ ≤ a) (hρ : ∀ i j, F i j ≠ 0 → dist (p i) (q j) ≤ ρ) (i : I) (j : J) :
    ‖F i j‖ ≤ a * Real.exp (δ * ρ) * Real.exp (-(δ * dist (p i) (q j))) := by
  by_cases h : F i j = 0
  · rw [h, norm_zero]
    positivity
  · rw [mul_assoc, ← Real.exp_add]
    have : 0 ≤ δ * ρ + -(δ * dist (p i) (q j)) := by
      have := mul_le_mul_of_nonneg_left (hρ i j h) hδ
      linarith
    calc ‖F i j‖ ≤ a := hF i j
      _ ≤ a * Real.exp (δ * ρ + -(δ * dist (p i) (q j))) :=
          le_mul_of_one_le_right ha (Real.one_le_exp this)

end Matrix
